import tkinter as tk
import ctypes
import heapq
import json
import math
import re
import struct
import zlib
from pathlib import Path
from tkinter import colorchooser, filedialog, messagebox, simpledialog
from tkinter import font as tkfont, ttk


class ObjectGraph:
	MAX_SPACING = 30

	def __init__(self, root):
		self.root = root
		self.program_directory = str(Path(__file__).resolve().parent)
		self.projects_directory = Path(self.program_directory) / "projects"
		self.extracts_directory = Path(self.program_directory) / "extracts"
		try:
			self.projects_directory.mkdir(parents=True, exist_ok=True)
			self.extracts_directory.mkdir(parents=True, exist_ok=True)
		except OSError as error:
			messagebox.showerror(
				"Erreur de dossiers",
				f"Impossible de créer les dossiers projects et extracts : {error}",
				parent=root)
			raise
		self.current_json_path = None
		self.load_history = []
		self.app_settings_path = Path(self.program_directory) / "param.json"
		self.legacy_app_settings_path = (
			Path(self.program_directory) / "COCO_settings.json")
		self.history_order_enabled = False
		self.connectors = []
		self.connection_types = []
		self.ask_connection_type = False
		self.port_spacing = 4
		self.link_spacing = 2
		self.legend_only_displayed = False
		self.filter_data_type = None
		self.filter_opacity = 25
		self.filter_opacity_var = tk.IntVar(root, value=self.filter_opacity)
		self.filter_opacity_text = tk.StringVar(
			root, value=f"{self.filter_opacity}%")
		self.filter_type_var = tk.StringVar(root, value="Aucun")
		self.filter_none_label = "Aucun"
		self.filter_type_choice = None
		root.title("COCO - Créateur d'Objets COnnectés")
		self.load_app_settings()
		root.state("zoomed")

		menu_bar = tk.Menu(root)
		file_menu = tk.Menu(menu_bar, tearoff=0)
		file_menu.add_command(
			label="Nouveau schéma", command=self.new_graph, accelerator="Ctrl+N")
		file_menu.add_command(
			label="Charger...", command=self.load_graph, accelerator="Ctrl+O")
		file_menu.add_command(
			label="Enregistrer...", command=self.save_graph, accelerator="Ctrl+S")
		file_menu.add_command(
			label="Exporter le schéma en PNG...", command=self.export_png,
			accelerator="Ctrl+Shift+S")
		file_menu.add_separator()
		file_menu.add_command(
			label="Quitter", command=self.close_application, accelerator="Ctrl+Q")
		file_menu.add_command(
			label="Quitter sans enregistrer", command=self.force_close_application,
			accelerator="Ctrl+Shift+Q")
		self.load_menu = file_menu
		file_menu.configure(postcommand=self.refresh_load_menu)
		self.refresh_load_menu()
		menu_bar.add_cascade(label="Fichier", menu=file_menu)

		create_menu = tk.Menu(menu_bar, tearoff=0)
		create_menu.add_command(label="Nouvel objet", command=self.add_node)
		create_menu.add_command(
			label="Connecter une sortie à une entrée", command=self.start_connection,
			accelerator="Shift+C")
		create_menu.add_separator()
		create_menu.add_command(
			label="Ajouter une entrée à l'objet sélectionné",
			command=lambda: self.add_selected_port("input"), accelerator="Shift+E")
		create_menu.add_command(
			label="Ajouter une sortie à l'objet sélectionné",
			command=lambda: self.add_selected_port("output"), accelerator="Shift+S")
		menu_bar.add_cascade(label="Création", menu=create_menu)

		lists_menu = tk.Menu(menu_bar, tearoff=0)
		lists_menu.add_command(
			label="Afficher la liste des objets...", command=self.show_object_list)
		lists_menu.add_command(
			label="Afficher la liste des liaisons...", command=self.show_edge_list)
		menu_bar.add_cascade(label="Liste d'objets", menu=lists_menu)

		settings_menu = tk.Menu(menu_bar, tearoff=0)
		settings_menu.add_command(
			label="Paramètres de l'application...",
			command=self.show_app_settings, accelerator="Ctrl+P")
		menu_bar.add_cascade(label="Paramètres", menu=settings_menu)

		help_menu = tk.Menu(menu_bar, tearoff=0)
		help_menu.add_command(label="Manuel utilisateur...", command=self.show_user_manual)
		help_menu.add_command(label="Légende", command=self.show_legend)
		menu_bar.add_cascade(label="Aide", menu=help_menu)
		root.config(menu=menu_bar)
		filter_bar = ttk.Frame(root, padding=(8, 2))
		filter_bar.pack(side="top", fill="x")
		ttk.Label(filter_bar, text="Filtre :").pack(side="left")
		self.filter_type_choice = ttk.Combobox(
			filter_bar, textvariable=self.filter_type_var,
			values=["Aucun"], state="readonly", width=22)
		self.filter_type_choice.pack(side="left", padx=(4, 8))
		self.filter_type_choice.bind(
			"<<ComboboxSelected>>", self.update_filter_from_bar)
		ttk.Button(
			filter_bar, text="Suppr Filtre",
			command=self.clear_filter).pack(side="left", padx=(0, 16))
		ttk.Label(filter_bar, text="Opacité :").pack(side="left")
		tk.Scale(
			filter_bar, from_=0, to=50, orient=tk.HORIZONTAL,
			showvalue=False, resolution=1, length=180,
			variable=self.filter_opacity_var,
			command=self.update_filter_opacity).pack(side="left", padx=4)
		ttk.Label(
			filter_bar, textvariable=self.filter_opacity_text).pack(side="left")
		root.protocol("WM_DELETE_WINDOW", self.close_application)
		root.bind("<Delete>", self.delete_selected_node)
		root.bind("<Shift-E>", lambda event: self.add_selected_port_shortcut("input", event))
		root.bind("<Shift-S>", lambda event: self.add_selected_port_shortcut("output", event))
		root.bind("<Shift-P>", self.toggle_selected_node_lock_shortcut)
		root.bind("<Shift-L>", self.toggle_selected_logical_display_shortcut)
		root.bind("<Shift-C>", self.start_connection_shortcut)
		root.bind("<Escape>", self.cancel_connection)
		root.bind(
			"<Control-q>", lambda event: self.run_shortcut(event, self.close_application))
		root.bind(
			"<Control-Shift-Q>",
			lambda event: self.run_shortcut(event, self.force_close_application))
		root.bind(
			"<Control-n>", lambda event: self.run_shortcut(event, self.new_graph))
		root.bind(
			"<Control-s>", lambda event: self.run_shortcut(event, self.save_graph))
		root.bind(
			"<Control-o>", lambda event: self.run_shortcut(
				event, lambda: self.load_graph(position_at_pointer=True)))
		root.bind(
			"<Control-p>",
			lambda event: self.run_shortcut(
				event, lambda: self.show_app_settings(position_at_pointer=True)))
		root.bind(
			"<Control-f>",
			lambda event: self.run_shortcut(
				event, lambda: self.show_filter(position_at_pointer=True)))
		root.bind(
			"<Control-Shift-S>",
			lambda event: self.run_shortcut(event, self.export_png))

		self.port_label_font = tkfont.Font(root=root, family="Arial", size=8)
		status_bar = tk.Frame(root, padx=8, pady=4)
		status_bar.pack(side="bottom", fill="x")
		self.status_label = tk.Label(status_bar, text="", anchor="w")
		self.status_label.pack(fill="x", expand=True, padx=12)

		self.canvas_background = "#f4f6f8"
		self.canvas = tk.Canvas(
			root, bg=self.canvas_background, highlightthickness=0)
		self.canvas.pack(fill="both", expand=True)
		self.nodes = {}
		self.edges = []
		self.refresh_filter_choices()
		self.port_label_boxes = {}
		self.is_dirty = False
		self.next_id = 1
		self.connecting = False
		self.connection_start = None
		self.drag_node = None
		self.last_pos = None
		self.moving_port = None
		self.port_drag_moved = False
		self.selected_node = None
		self.resizing_node = None
		self.resize_corner = None
		self.resize_anchor = None
		self.object_list_window = None
		self.object_listbox = None
		self.object_list_ids = []
		self.edge_list_window = None
		self.edge_listbox = None
		self.edge_list_ids = []

		self.canvas.bind("<Button-1>", self.on_click)
		self.canvas.bind("<Button-2>", self.add_node_at_pointer)
		self.canvas.bind("<B1-Motion>", self.on_drag)
		self.canvas.bind("<ButtonRelease-1>", self.on_release)
		self.canvas.bind("<Double-Button-1>", self.open_properties)
		self.canvas.bind("<Button-3>", self.show_context_menu)
		self.canvas.bind("<Configure>", self.on_canvas_resize)
		self.add_node()
		self.is_dirty = False

	def load_app_settings(self):
		settings = None
		migrate_settings = False
		for settings_path in (
				self.app_settings_path, self.legacy_app_settings_path):
			try:
				with settings_path.open("r", encoding="utf-8") as settings_file:
					settings = json.load(settings_file)
			except FileNotFoundError:
				continue
			except (OSError, UnicodeError, ValueError) as error:
				messagebox.showerror(
					"Paramètres illisibles",
					f"Impossible de charger les paramètres de l'application : {error}",
					parent=self.root)
				return
			migrate_settings = settings_path == self.legacy_app_settings_path
			break
		else:
			return

		try:
			connectors = self.validate_catalog(settings.get("connectors"))
			connection_types = self.validate_connection_types(
				settings.get("connection_types", []))
			ask_connection_type = settings.get("ask_connection_type", False)
			if type(ask_connection_type) is not bool:
				raise ValueError("l'option de choix du type de connexion est invalide.")
			port_spacing = self.validate_spacing(
				settings.get("port_spacing", 4), "l'écart minimal entre ports")
			link_spacing = self.validate_spacing(
				settings.get("link_spacing", 2), "l'écart minimal entre liens")
			legend_only_displayed = settings.get(
				"legend_only_displayed", False)
			if type(legend_only_displayed) is not bool:
				raise ValueError("l'option de filtrage de la légende est invalide.")
			history_order_enabled = settings.get(
				"history_order_enabled", False)
			if type(history_order_enabled) is not bool:
				raise ValueError("l'option d'affichage par historique est invalide.")
			load_history = self.validate_load_history(
				settings.get("load_history", []))
		except (AttributeError, ValueError) as error:
			messagebox.showerror(
				"Paramètres invalides",
				f"Le fichier des paramètres de l'application est invalide : {error}",
				parent=self.root)
			return
		self.connectors = connectors
		self.connection_types = connection_types
		self.ask_connection_type = ask_connection_type
		self.port_spacing = port_spacing
		self.link_spacing = link_spacing
		self.legend_only_displayed = legend_only_displayed
		self.history_order_enabled = history_order_enabled
		self.load_history = load_history
		if migrate_settings:
			self.save_app_settings({
				"connectors": self.connectors,
				"connection_types": self.connection_types,
				"ask_connection_type": self.ask_connection_type,
				"port_spacing": self.port_spacing,
				"link_spacing": self.link_spacing,
				"legend_only_displayed": self.legend_only_displayed}, self.root)

	def save_history_order_setting(self, enabled, parent):
		previous_value = self.history_order_enabled
		self.history_order_enabled = enabled
		if self.save_app_settings({
				"connectors": self.connectors,
				"connection_types": self.connection_types,
				"ask_connection_type": self.ask_connection_type,
				"port_spacing": self.port_spacing,
				"link_spacing": self.link_spacing,
				"legend_only_displayed": self.legend_only_displayed}, parent):
			return True
		self.history_order_enabled = previous_value
		return False

	def validate_catalog(self, values):
		if not isinstance(values, list):
			raise ValueError("la liste des connecteurs est requise.")
		unique_values = set()
		for value in values:
			if (not isinstance(value, str) or not value.strip()
					or len(value) > 100 or value.casefold() in unique_values):
				raise ValueError("un nom est vide, trop long ou présent plusieurs fois.")
			unique_values.add(value.casefold())
		return values

	def validate_spacing(self, value, label):
		if type(value) is not int or value < 0:
			raise ValueError(f"{label} doit être un entier positif ou nul.")
		return min(value, self.MAX_SPACING)

	def validate_load_history(self, values):
		if not isinstance(values, list):
			raise ValueError("l'historique des chargements est invalide.")
		validated = []
		unique_names = set()
		for name in values:
			path = Path(name) if isinstance(name, str) else None
			normalized_name = path.as_posix() if path is not None else ""
			if (not isinstance(name, str) or not name
					or path.is_absolute() or path.drive or ".." in path.parts
					or path.suffix.casefold() != ".json"
					or normalized_name.casefold() in unique_names):
				raise ValueError("un nom de fichier de l'historique est invalide.")
			unique_names.add(normalized_name.casefold())
			validated.append(normalized_name)
		return validated

	def validate_connection_types(self, values):
		if not isinstance(values, list):
			raise ValueError("la liste des types de connexion est invalide.")
		validated = []
		unique_names = set()
		for value in values:
			if not isinstance(value, dict):
				raise ValueError("un type de connexion est invalide.")
			name = value.get("name")
			color = value.get("color")
			style = value.get("style")
			data_type = value.get("data_type", "")
			width = value.get("width", 2)
			if isinstance(name, str):
				name = name.strip()
			if (not isinstance(name, str) or not name.strip() or len(name) > 100
					or name.casefold() in unique_names
					or not isinstance(color, str)
					or color and not re.fullmatch(r"#[0-9a-fA-F]{6}", color)
					or style not in ("", "solid", "dot", "alternate")
					or not isinstance(data_type, str) or len(data_type) > 100
					or type(width) is not int or width < 1):
				raise ValueError("les paramètres d'un type de connexion sont invalides.")
			unique_names.add(name.casefold())
			validated.append({
				"name": name.strip(), "color": color, "style": style,
				"data_type": data_type.strip(), "width": width})
		return validated

	def save_app_settings(self, settings, parent):
		settings = dict(settings)
		settings["load_history"] = list(self.load_history)
		settings["history_order_enabled"] = self.history_order_enabled
		try:
			with self.app_settings_path.open("w", encoding="utf-8") as settings_file:
				json.dump(settings, settings_file, ensure_ascii=False, indent=2)
		except OSError as error:
			messagebox.showerror(
				"Erreur d'enregistrement",
				f"Impossible d'enregistrer les paramètres de l'application : {error}",
				parent=parent)
			return False
		return True

	def show_app_settings(self, position_at_pointer=False):
		window = tk.Toplevel(self.root)
		window.title("Paramètres de l'application")
		window.geometry("980x560")
		window.transient(self.root)
		working_catalogs = {"connectors": list(self.connectors)}
		working_connection_types = [
			dict(connection_type) for connection_type in self.connection_types]
		original_type_names = {
			id(connection_type): connection_type["name"]
			for connection_type in working_connection_types}
		ask_connection_type_var = tk.BooleanVar(
			window, value=self.ask_connection_type)
		port_spacing_var = tk.IntVar(window, value=self.port_spacing)
		link_spacing_var = tk.IntVar(window, value=self.link_spacing)
		legend_only_displayed_var = tk.BooleanVar(
			window, value=self.legend_only_displayed)

		notebook = ttk.Notebook(window)
		notebook.pack(fill="both", expand=True, padx=10, pady=10)
		for key, title in (("connectors", "Connecteurs"),):
			tab = ttk.Frame(notebook, padding=10)
			notebook.add(tab, text=title)
			listbox = tk.Listbox(tab, selectmode=tk.EXTENDED, exportselection=False)
			listbox.pack(fill="both", expand=True)
			for value in working_catalogs[key]:
				listbox.insert(tk.END, value)
			entry = ttk.Entry(tab)
			entry.pack(fill="x", pady=(8, 4))

			def add_value(setting_key=key, catalog_list=listbox, value_entry=entry):
				value = value_entry.get().strip()
				if not value or len(value) > 100:
					messagebox.showerror(
						"Nom invalide", "Saisissez un nom de 1 à 100 caractères.",
						parent=window)
					return
				if any(existing.casefold() == value.casefold()
					   for existing in working_catalogs[setting_key]):
					messagebox.showerror(
						"Nom déjà utilisé", "Ce nom existe déjà dans cette liste.",
						parent=window)
					return
				working_catalogs[setting_key].append(value)
				catalog_list.insert(tk.END, value)
				value_entry.delete(0, tk.END)

			def remove_values(setting_key=key, catalog_list=listbox):
				for index in reversed(catalog_list.curselection()):
					catalog_list.delete(index)
					del working_catalogs[setting_key][index]

			actions = ttk.Frame(tab)
			actions.pack(fill="x", pady=(4, 0))
			ttk.Button(actions, text="Ajouter", command=add_value).pack(side="left")
			ttk.Button(
				actions, text="Supprimer la sélection", command=remove_values
			).pack(side="left", padx=8)

		connection_types_tab = ttk.Frame(notebook, padding=10)
		notebook.insert(0, connection_types_tab, text="Types de connexion")
		table_container = ttk.Frame(connection_types_tab)
		table_container.pack(fill="both", expand=True)
		table_canvas = tk.Canvas(table_container, highlightthickness=0)
		table_scrollbar = ttk.Scrollbar(
			table_container, orient="vertical", command=table_canvas.yview)
		table_canvas.configure(yscrollcommand=table_scrollbar.set)
		table_scrollbar.pack(side="right", fill="y")
		table_canvas.pack(side="left", fill="both", expand=True)
		table_frame = ttk.Frame(table_canvas)
		table_window = table_canvas.create_window(
			(0, 0), window=table_frame, anchor="nw")
		table_frame.bind(
			"<Configure>",
			lambda _event: table_canvas.configure(
				scrollregion=table_canvas.bbox("all")))
		table_canvas.bind(
			"<Configure>",
			lambda event: table_canvas.itemconfigure(
				table_window, width=event.width))

		style_labels = {
			"solid": "Complet", "dot": "Pointillés",
			"alternate": "Alternance"}

		def move_connection_type(connection_type, offset):
			index = working_connection_types.index(connection_type)
			target_index = index + offset
			if not 0 <= target_index < len(working_connection_types):
				return
			working_connection_types.pop(index)
			working_connection_types.insert(target_index, connection_type)
			render_connection_types()

		def render_connection_types(focus_item=None):
			for child in table_frame.winfo_children():
				child.destroy()
			for column, (heading, weight, minimum) in enumerate((
					("", 0, 30), ("", 0, 30), ("Nom", 3, 150),
					("Couleur", 0, 64), ("Taille (px)", 0, 100),
					("Type de trait", 1, 125),
					("Ce qui y transite", 3, 180), ("", 0, 32))):
				table_frame.grid_columnconfigure(
					column, weight=weight, minsize=minimum)
				ttk.Label(
					table_frame, text=heading, anchor="w"
				).grid(row=0, column=column, sticky="ew", padx=3, pady=(0, 5))

			name_entry_to_focus = None
			for index, connection_type in enumerate(working_connection_types):
				row = index + 1
				ttk.Button(
					table_frame, text="^", width=2,
					state="disabled" if index == 0 else "normal",
					command=lambda item=connection_type:
						move_connection_type(item, -1)
				).grid(row=row, column=0, padx=2, pady=2)
				ttk.Button(
					table_frame, text="v", width=2,
					state=("disabled"
						   if index == len(working_connection_types) - 1
						   else "normal"),
					command=lambda item=connection_type:
						move_connection_type(item, 1)
				).grid(row=row, column=1, padx=2, pady=2)

				name_var = tk.StringVar(
					window, value=connection_type["name"])
				name_var.trace_add(
					"write",
					lambda *_args, item=connection_type, variable=name_var:
						item.update({"name": variable.get()}))
				name_entry = ttk.Entry(table_frame, textvariable=name_var)
				name_entry.grid(
					row=row, column=2, sticky="ew", padx=3, pady=2)
				if connection_type is focus_item:
					name_entry_to_focus = name_entry

				color = connection_type["color"]
				color_button = tk.Button(
					table_frame, text="     ", width=5, relief="raised",
					background=color or table_canvas.cget("background"))
				color_button.grid(
					row=row, column=3, sticky="ew", padx=3, pady=2)

				def choose_color(item=connection_type, button=color_button):
					_, selected_color = colorchooser.askcolor(
						color=item["color"] or None, parent=window,
						title="Choisir la couleur")
					if selected_color:
						item["color"] = selected_color
						button.config(background=selected_color)

				color_button.config(command=choose_color)

				size_frame = ttk.Frame(table_frame)
				size_frame.grid(
					row=row, column=4, sticky="ew", padx=3, pady=2)
				size_var = tk.StringVar(
					window, value=str(connection_type["width"]))
				ttk.Label(
					size_frame, textvariable=size_var, width=3,
					anchor="center").pack(side="left", padx=(0, 2))

				def adjust_connection_width(item, variable, amount):
					item["width"] = max(1, item["width"] + amount)
					variable.set(str(item["width"]))

				ttk.Button(
					size_frame, text="^", width=2,
					command=lambda item=connection_type, variable=size_var:
						adjust_connection_width(item, variable, 1)
				).pack(side="left", padx=1)
				ttk.Button(
					size_frame, text="v", width=2,
					command=lambda item=connection_type, variable=size_var:
						adjust_connection_width(item, variable, -1)
				).pack(side="left", padx=1)

				style_var = tk.StringVar(
					window, value=style_labels.get(
						connection_type["style"], ""))
				style_choice = ttk.Combobox(
					table_frame, textvariable=style_var,
					values=list(style_labels.values()), state="readonly")
				style_choice.grid(
					row=row, column=5, sticky="ew", padx=3, pady=2)

				def update_style(_event, item=connection_type, variable=style_var):
					item["style"] = next(
						(key for key, label in style_labels.items()
						 if label == variable.get()), "")

				style_choice.bind("<<ComboboxSelected>>", update_style)

				flow_var = tk.StringVar(
					window, value=connection_type["data_type"])
				flow_var.trace_add(
					"write",
					lambda *_args, item=connection_type, variable=flow_var:
						item.update({"data_type": variable.get()}))
				ttk.Entry(
					table_frame, textvariable=flow_var
				).grid(row=row, column=6, sticky="ew", padx=3, pady=2)

				ttk.Button(
					table_frame, text="X",
					command=lambda item=connection_type:
						remove_connection_type(item)
				).grid(row=row, column=7, padx=3, pady=2)

			table_canvas.update_idletasks()
			if name_entry_to_focus is not None:
				name_entry_to_focus.focus_set()
				table_canvas.yview_moveto(1.0)

		def remove_connection_type(connection_type):
			working_connection_types.remove(connection_type)
			render_connection_types()

		def add_connection_type():
			connection_type = {
				"name": "", "color": "", "style": "solid", "data_type": "",
				"width": 2}
			working_connection_types.append(connection_type)
			render_connection_types(focus_item=connection_type)

		render_connection_types()
		ttk.Button(
			connection_types_tab, text="Ajouter un type",
			command=add_connection_type).pack(anchor="w", pady=(6, 0))

		general_tab = ttk.Frame(notebook, padding=10)
		notebook.add(general_tab, text="Options générales")
		ttk.Checkbutton(
			general_tab,
			text="Demander le type de connexion lors de la création d'une liaison",
			variable=ask_connection_type_var
		).grid(row=0, column=0, columnspan=4, sticky="w", pady=(0, 12))

		def adjust_spacing(variable, amount):
			variable.set(min(
				self.MAX_SPACING, max(0, variable.get() + amount)))

		for row, (label, variable) in enumerate((
				("Écart minimal entre ports (px)", port_spacing_var),
				("Écart minimal entre liens (px)", link_spacing_var)), start=1):
			ttk.Label(general_tab, text=label).grid(
				row=row, column=0, sticky="w", padx=(0, 16), pady=4)
			ttk.Label(
				general_tab, textvariable=variable, width=4,
				anchor="center").grid(row=row, column=1, padx=4)
			ttk.Button(
				general_tab, text="^", width=2,
				command=lambda value=variable: adjust_spacing(value, 1)
			).grid(row=row, column=2, padx=2)
			ttk.Button(
				general_tab, text="v", width=2,
				command=lambda value=variable: adjust_spacing(value, -1)
			).grid(row=row, column=3, padx=2)
		ttk.Checkbutton(
			general_tab,
			text="Limiter la légende aux liens affichés dans le schéma",
			variable=legend_only_displayed_var
		).grid(row=3, column=0, columnspan=4, sticky="w", pady=(12, 0))
		notebook.select(connection_types_tab)

		buttons = ttk.Frame(window, padding=(10, 0, 10, 10))
		buttons.pack(fill="x")

		def save_settings():
			settings = {
				"connectors": working_catalogs["connectors"],
				"connection_types": working_connection_types,
				"ask_connection_type": ask_connection_type_var.get(),
				"port_spacing": port_spacing_var.get(),
				"link_spacing": link_spacing_var.get(),
				"legend_only_displayed": legend_only_displayed_var.get()}
			try:
				settings["connectors"] = self.validate_catalog(
					settings["connectors"])
				settings["connection_types"] = self.validate_connection_types(
					settings["connection_types"])
				settings["port_spacing"] = self.validate_spacing(
					settings["port_spacing"], "l'écart minimal entre ports")
				settings["link_spacing"] = self.validate_spacing(
					settings["link_spacing"], "l'écart minimal entre liens")
			except ValueError as error:
				messagebox.showerror(
					"Paramètres invalides", str(error), parent=window)
				return
			if self.save_app_settings(settings, window):
				previous_connection_types = self.connection_types
				renamed_types = {}
				for working_type, saved_type in zip(
						working_connection_types, settings["connection_types"]):
					original_name = original_type_names.get(id(working_type))
					if (original_name is not None
							and original_name != saved_type["name"]):
						renamed_types[original_name] = saved_type["name"]
				self.connectors = list(settings["connectors"])
				self.connection_types = settings["connection_types"]
				self.ask_connection_type = settings["ask_connection_type"]
				self.port_spacing = settings["port_spacing"]
				self.link_spacing = settings["link_spacing"]
				self.legend_only_displayed = settings[
					"legend_only_displayed"]
				self.refresh_filter_choices()
				self.sync_connection_type_edges(
					previous_connection_types, renamed_types)
				self.draw_edges()
				window.destroy()

		ttk.Button(buttons, text="Enregistrer", command=save_settings).pack(
			side="right")
		ttk.Button(buttons, text="Annuler", command=window.destroy).pack(
			side="right", padx=(0, 8))
		if position_at_pointer:
			self.position_window_at_pointer(window, *self.root.winfo_pointerxy())
		window.grab_set()

	def sync_connection_type_edges(
			self, previous_connection_types, renamed_types=None):
		renamed_types = {} if renamed_types is None else renamed_types
		previous_types = {
			connection_type["name"]: connection_type
			for connection_type in previous_connection_types}
		previous_names = {
			connection_type["name"] for connection_type in previous_connection_types}
		current_types = {
			connection_type["name"]: connection_type
			for connection_type in self.connection_types}
		changed = False
		for edge in self.edges:
			original_type_name = edge.get("connection_type", "")
			type_name = original_type_name
			if type_name in renamed_types:
				type_name = renamed_types[type_name]
				edge["connection_type"] = type_name
				changed = True
			connection_type = current_types.get(type_name)
			previous_type = previous_types.get(original_type_name)
			previous_width = (
				previous_type.get("width", 2) if previous_type is not None else 2)
			current_width = (
				connection_type.get("width", 2)
				if connection_type is not None else 2)
			if previous_width != current_width:
				changed = True
			if connection_type is not None:
				updated_properties = {
					"color": connection_type["color"] or "#000000",
					"style": connection_type["style"] or "solid",
					"data_type": connection_type["data_type"]}
			elif type_name in previous_names:
				updated_properties = {
					"connection_type": "", "color": "#000000",
					"style": "solid", "data_type": ""}
			else:
				continue
			for key, value in updated_properties.items():
				if edge.get(key) != value:
					edge[key] = value
					changed = True
		if changed:
			self.is_dirty = True
			self.draw_edges()

	def available_data_types(self):
		values = []
		for connection_type in self.connection_types:
			value = connection_type["data_type"]
			if value and value not in values:
				values.append(value)
		for edge in self.edges:
			value = edge.get("data_type", "")
			if value and value not in values:
				values.append(value)
		return values

	def filter_choices(self, empty_label):
		filter_types = self.available_data_types()
		if self.filter_data_type is not None and self.filter_data_type not in filter_types:
			filter_types.append(self.filter_data_type)
		no_filter_label = empty_label
		suffix = 2
		while no_filter_label in filter_types:
			no_filter_label = f"{empty_label} ({suffix})"
			suffix += 1
		return [no_filter_label] + filter_types, no_filter_label

	def refresh_filter_choices(self):
		if self.filter_type_choice is None:
			return
		choices, self.filter_none_label = self.filter_choices("Aucun")
		self.filter_type_choice.configure(values=choices)
		self.filter_type_var.set(
			self.filter_none_label
			if self.filter_data_type is None else self.filter_data_type)

	def update_filter_from_bar(self, _event=None):
		selected_filter = self.filter_type_var.get()
		self.filter_data_type = (
			None if selected_filter == self.filter_none_label else selected_filter)
		self.draw_edges()
		self.root.after_idle(self.root.focus_set)

	def clear_filter(self):
		self.filter_data_type = None
		self.refresh_filter_choices()
		self.draw_edges()

	def show_filter(self, position_at_pointer=False):
		window = tk.Toplevel(self.root)
		window.title("Filtre des connexions")
		window.geometry("420x220")
		window.transient(self.root)

		filter_types = self.available_data_types()
		if self.filter_data_type is not None and self.filter_data_type not in filter_types:
			filter_types.append(self.filter_data_type)
		no_filter_label = "Aucun filtre"
		suffix = 2
		while no_filter_label in filter_types:
			no_filter_label = f"Aucun filtre ({suffix})"
			suffix += 1
		choices = [no_filter_label] + filter_types
		current_index = (
			0 if self.filter_data_type is None
			else filter_types.index(self.filter_data_type) + 1)

		content = ttk.Frame(window, padding=12)
		content.pack(fill="both", expand=True)
		ttk.Label(content, text="Type de données à mettre en évidence :").pack(
			anchor="w")
		type_choice = ttk.Combobox(
			content, values=choices, state="readonly")
		type_choice.current(current_index)
		type_choice.pack(fill="x", pady=(4, 12))

		def update_type(_event=None):
			index = type_choice.current()
			if index < 0:
				return
			self.filter_data_type = None if index == 0 else filter_types[index - 1]
			self.refresh_filter_choices()
			self.draw_edges()

		type_choice.bind("<<ComboboxSelected>>", update_type)

		opacity_frame = ttk.LabelFrame(
			content, text="Opacité des autres connexions (%)", padding=6)
		opacity_frame.pack(side="bottom", fill="x")
		ttk.Label(
			opacity_frame, textvariable=self.filter_opacity_text).pack(anchor="e")

		opacity_scale = tk.Scale(
			opacity_frame, from_=0, to=50, orient=tk.HORIZONTAL,
			showvalue=False, resolution=1, variable=self.filter_opacity_var,
			command=self.update_filter_opacity)
		opacity_scale.pack(fill="x")

		if position_at_pointer:
			self.position_window_at_pointer(window, *self.root.winfo_pointerxy())
		window.grab_set()

	def update_filter_opacity(self, value):
		self.filter_opacity = max(0, min(50, int(float(value))))
		self.filter_opacity_var.set(self.filter_opacity)
		self.filter_opacity_text.set(f"{self.filter_opacity}%")
		self.draw_edges()

	def edge_display_color(self, edge):
		if (self.filter_data_type is None
				or edge.get("data_type", "") == self.filter_data_type):
			return edge["color"]

		opacity = max(0, min(50, self.filter_opacity)) / 100
		background = self.canvas.cget("background")
		foreground_rgb = tuple(
			int(edge["color"][index:index + 2], 16) for index in (1, 3, 5))
		background_rgb = tuple(
			int(background[index:index + 2], 16) for index in (1, 3, 5))
		return "#{:02x}{:02x}{:02x}".format(*(
			round(bg + (fg - bg) * opacity)
			for fg, bg in zip(foreground_rgb, background_rgb)))

	def edge_display_width(self, edge):
		connection_type_name = edge.get("connection_type", "")
		for connection_type in self.connection_types:
			if connection_type["name"] == connection_type_name:
				width = connection_type["width"]
				break
		else:
			width = 2
		if (self.filter_data_type is not None
				and edge.get("data_type", "") == self.filter_data_type):
			return width * 2
		return width

	def apply_connection_type_to_edge(self, edge, connection_type_name):
		connection_type = next(
			(item for item in self.connection_types
			 if item["name"] == connection_type_name),
			None)
		if connection_type is None:
			edge.update({
				"connection_type": "", "color": "#000000",
				"style": "solid", "data_type": ""})
			return
		edge.update({
			"connection_type": connection_type_name,
			"color": connection_type["color"] or "#000000",
			"style": connection_type["style"] or "solid",
			"data_type": connection_type["data_type"]})

	def add_node(self, x=None, y=None):
		node_id = self.next_id
		self.next_id += 1
		if x is None or y is None:
			x = 130 + ((node_id - 1) % 4) * 220
			y = 130 + ((node_id - 1) // 4) * 220
		self.create_node(node_id, f"Objet {node_id}", x, y)
		self.draw_edges()
		self.is_dirty = True

	def add_node_at_pointer(self, event):
		if event.state & 0x0001:
			self.add_source(event.x, event.y)
			return
		self.add_node(event.x, event.y)

	def add_source(self, x, y):
		source_number = max(
			(node.get("source_number", 0) for node in self.nodes.values()
			 if node.get("kind") == "source"),
			default=0) + 1
		node_id = self.next_id
		self.next_id += 1
		self.create_node(
			node_id, f"Source {source_number}", x, y,
			color="#000000", shape="oval", width=20, height=20,
			inputs=[], outputs=[{"id": 1, "name": "S1", "connector": ""}],
			outline_color="#000000", text_color="#000000",
			kind="source", source_number=source_number)
		self.set_selected_node(node_id)
		self.draw_edges()
		self.is_dirty = True
		self.status_label.config(
			text=f"{self.nodes[node_id]['name']} créée.")

	def create_node(self, node_id, name, x, y, color="#ffffff", shape="rectangle",
					width=None, height=None, inputs=None, outputs=None,
					outline_color="#000000", text_color="#000000",
					text_size=10, text_font="Arial",
					distribution_matrix=False, locked=False,
					logical_functions=None, logical_display=False,
					kind="object", source_number=0, source_on=False,
					source_connection_type=""):
		width = 140 if width is None else width
		height = 140 if height is None else height
		node = {
			"name": name, "color": color, "shape": shape,
			"x": x, "y": y, "width": width, "height": height,
			"inputs": inputs if inputs is not None else [],
			"outputs": outputs if outputs is not None else [],
			"outline_color": outline_color, "text_color": text_color,
			"text_size": text_size, "text_font": text_font,
			"distribution_matrix": distribution_matrix, "locked": locked,
			"logical_functions": (
				logical_functions if logical_functions is not None else []),
			"logical_display": logical_display, "kind": kind,
			"source_number": source_number, "source_on": source_on,
			"source_connection_type": source_connection_type}
		self.constrain_node_to_canvas(node)
		self.nodes[node_id] = node
		self.draw_node(node_id, node["x"], node["y"])
		self.refresh_object_list()

	def port_label_overhang(self, ports):
		return max(
			[8] + [self.port_label_font.measure(port["name"]) + 12 for port in ports])

	def constrain_node_to_canvas(self, node):
		canvas_width = self.canvas.winfo_width()
		canvas_height = self.canvas.winfo_height()
		if canvas_width < 20 or canvas_height < 20:
			return False

		horizontal_space = canvas_width - 20
		left_margin = min(
			self.port_label_overhang(node["inputs"]), horizontal_space // 2)
		right_margin = min(
			self.port_label_overhang(node["outputs"]),
			horizontal_space - left_margin)
		vertical_margin = min(8, (canvas_height - 20) // 2)
		top_margin = bottom_margin = vertical_margin
		max_width = canvas_width - left_margin - right_margin
		max_height = canvas_height - top_margin - bottom_margin

		old_geometry = (node["x"], node["y"], node["width"], node["height"])
		node["width"] = min(node["width"], max_width)
		node["height"] = min(node["height"], max_height)
		node["x"] = max(
			left_margin + node["width"] / 2,
			min(node["x"], canvas_width - right_margin - node["width"] / 2))
		node["y"] = max(
			top_margin + node["height"] / 2,
			min(node["y"], canvas_height - bottom_margin - node["height"] / 2))
		return old_geometry != (
			node["x"], node["y"], node["width"], node["height"])

	def on_canvas_resize(self, _event):
		changed_nodes = []
		for node_id, node in self.nodes.items():
			if self.constrain_node_to_canvas(node):
				changed_nodes.append(node_id)
		for node_id in changed_nodes:
			self.canvas.delete(f"node:{node_id}")
			node = self.nodes[node_id]
			self.draw_node(node_id, node["x"], node["y"])
		if changed_nodes:
			self.is_dirty = True
			if self.selected_node in changed_nodes:
				self.draw_resize_handles()
		if self.edges:
			self.draw_edges()

	def default_node_size(self, shape):
		return (124, 68) if shape == "diamond" else (110, 56)

	def draw_node(self, node_id, x, y):
		node = self.nodes[node_id]
		half_width = node["width"] / 2
		half_height = node["height"] / 2
		tags = (f"node:{node_id}",)
		self.canvas.delete(f"node-lock:{node_id}")
		self.canvas.delete(f"node-logic:{node_id}")
		is_source = node.get("kind") == "source"
		logical_display = (
			not is_source and node.get("logical_display", False)
			and node.get("distribution_matrix", False))
		if is_source:
			if node.get("source_on", False):
				source_type = next(
					(item for item in self.connection_types
					 if item["name"] == node.get("source_connection_type", "")),
					None)
				fill_color = (
					(source_type["color"] or "#000000")
					if source_type is not None else "#ff0000")
			else:
				fill_color = "#000000"
		else:
			fill_color = "#ffffff" if logical_display else node["color"]
		if node["shape"] == "rectangle":
			shape_item = self.canvas.create_rectangle(
				x - half_width, y - half_height, x + half_width, y + half_height,
				fill=fill_color,
				outline=node["outline_color"], width=2, tags=tags)
		elif node["shape"] == "diamond":
			shape_item = self.canvas.create_polygon(
				x, y - half_height, x + half_width, y,
				x, y + half_height, x - half_width, y,
				fill=fill_color, outline=node["outline_color"], width=2, tags=tags)
		else:
			shape_item = self.canvas.create_oval(
				x - half_width, y - half_height, x + half_width, y + half_height,
				fill=fill_color,
				outline=node["outline_color"], width=2, tags=tags)
		if logical_display:
			self.draw_logical_representation(node_id)
		if node.get("locked", False):
			left, top = x - half_width, y - half_height
			right, bottom = x + half_width, y + half_height
			if node["shape"] == "diamond":
				top_depth = min(10, half_height / 2)
				top_span = half_width * top_depth / half_height
				right_depth = min(10, half_width / 2)
				right_span = half_height * right_depth / half_width
				bottom_depth = min(10, half_height / 2)
				bottom_span = half_width * bottom_depth / half_height
				left_depth = min(10, half_width / 2)
				left_span = half_height * left_depth / half_width
				triangles = (
					(x, top, x - top_span, top + top_depth,
					 x + top_span, top + top_depth),
					(right, y, right - right_depth, y - right_span,
					 right - right_depth, y + right_span),
					(x, bottom, x - bottom_span, bottom - bottom_depth,
					 x + bottom_span, bottom - bottom_depth),
					(left, y, left + left_depth, y - left_span,
					 left + left_depth, y + left_span))
			elif node["shape"] == "oval":
				marker_size = 8
				offset_x = half_width * 0.62
				offset_y = half_height * 0.62
				triangles = (
					(x - offset_x, y - offset_y,
					 x - offset_x + marker_size, y - offset_y,
					 x - offset_x, y - offset_y + marker_size),
					(x + offset_x, y - offset_y,
					 x + offset_x - marker_size, y - offset_y,
					 x + offset_x, y - offset_y + marker_size),
					(x + offset_x, y + offset_y,
					 x + offset_x - marker_size, y + offset_y,
					 x + offset_x, y + offset_y - marker_size),
					(x - offset_x, y + offset_y,
					 x - offset_x + marker_size, y + offset_y,
					 x - offset_x, y + offset_y - marker_size))
			else:
				marker_size = 10
				triangles = (
					(left, top, left + marker_size, top,
					 left, top + marker_size),
					(right, top, right - marker_size, top,
					 right, top + marker_size),
					(right, bottom, right - marker_size, bottom,
					 right, bottom - marker_size),
					(left, bottom, left + marker_size, bottom,
					 left, bottom - marker_size))
			for triangle in triangles:
				self.canvas.create_polygon(
					*triangle, fill="#e53935", outline="#9b1c1c", width=1,
					tags=(f"node:{node_id}", f"node-lock:{node_id}"))
		text = self.canvas.create_text(
			x, y + half_height + 3 if is_source else y,
			text=node["name"] if is_source else (
				"" if logical_display else node["name"]),
			anchor="n" if is_source else "center",
			font=(node["text_font"], node["text_size"]),
			fill=node["text_color"], tags=tags)
		node["shape_item"] = shape_item
		node["text"] = text
		self.draw_ports(node_id)
		self.canvas.tag_raise(f"node:{node_id}")

	def draw_logical_representation(self, node_id):
		node = self.nodes[node_id]
		for function in node.get("logical_functions", []):
			cases = self.logical_function_cases(function)
			if not cases:
				continue
			case_index = function.get("active_case", 0) % len(cases)
			source_direction = function["source_direction"]
			source_ports = node[source_direction + "s"]
			source_port = next(
				(port for port in source_ports
				 if port["id"] == function["source_port"]), None)
			if source_port is None:
				continue
			source_position = self.node_port_position(
				node, source_direction, source_port)
			opposite_direction = (
				"output" if source_direction == "input" else "input")
			opposite_ports = node[opposite_direction + "s"]
			for port_id in cases[case_index]:
				opposite_port = next(
					(port for port in opposite_ports if port["id"] == port_id),
					None)
				if opposite_port is None:
					continue
				opposite_position = self.node_port_position(
					node, opposite_direction, opposite_port)
				self.canvas.create_line(
					*source_position, *opposite_position,
					fill="#000000", width=2,
					tags=(f"node:{node_id}", f"node-logic:{node_id}"))

	def draw_ports(self, node_id, routes=None, occupied_label_boxes=None):
		node = self.nodes[node_id]
		label_boxes = []
		if occupied_label_boxes is None:
			occupied_label_boxes = []
		self.canvas.delete(f"node-port:{node_id}")
		for direction, ports in (("input", node["inputs"]), ("output", node["outputs"])):
			default_indices = {
				port["id"]: index for index, port in enumerate(ports)}
			for port in ports:
				x, y = self.node_port_position(
					node, direction, port, default_indices, len(ports))
				tags = (f"node:{node_id}", f"node-port:{node_id}", "port",
						f"port:{node_id}:{direction}:{port['id']}")
				fill_color = self.port_fill_color(node_id, direction, port["id"])
				if direction == "output":
					normal_x, normal_y = self.port_outward_normal(
						{"node": node_id, "port": port["id"]}, "outputs")
					tangent_x, tangent_y = -normal_y, normal_x
					tip = (x + normal_x * 7, y + normal_y * 7)
					base = (x - normal_x * 4, y - normal_y * 4)
					self.canvas.create_polygon(
						*tip,
						base[0] + tangent_x * 5, base[1] + tangent_y * 5,
						base[0] - tangent_x * 5, base[1] - tangent_y * 5,
						fill=fill_color, outline="#285a86", width=2, tags=tags)
				else:
					self.canvas.create_oval(
						x - 5, y - 5, x + 5, y + 5, fill=fill_color,
						outline="#285a86", width=2, tags=tags)
				normal_x, normal_y = self.port_outward_normal(
					{"node": node_id, "port": port["id"]}, direction + "s")
				label_x, label_y, anchor, label_box = self.position_port_label(
					x, y, normal_x, normal_y, port["name"], routes,
					occupied_label_boxes)
				label_boxes.append(label_box)
				occupied_label_boxes.append(label_box)
				self.canvas.create_text(
					label_x, label_y, text=port["name"], anchor=anchor,
					font=self.port_label_font, fill="#263746", tags=tags)
		self.port_label_boxes[node_id] = label_boxes

	def port_fill_color(self, node_id, direction, port_id):
		endpoint_key = "source" if direction == "output" else "target"
		endpoint = {"node": node_id, "port": port_id}
		connected_edges = [
			edge for edge in self.edges if edge[endpoint_key] == endpoint]
		if self.filter_data_type is not None:
			matching_edges = [
				edge for edge in connected_edges
				if edge.get("data_type", "") == self.filter_data_type]
			if matching_edges:
				connected_edges = matching_edges
		if not connected_edges:
			return "white"
		return connected_edges[0]["color"]

	def port_label_box(self, x, y, text, anchor):
		width = self.port_label_font.measure(text)
		height = self.port_label_font.metrics("linespace")
		if anchor == "e":
			left, top = x - width, y - height / 2
		elif anchor == "w":
			left, top = x, y - height / 2
		elif anchor == "s":
			left, top = x - width / 2, y - height
		else:
			left, top = x - width / 2, y
		return left - 3, top - 3, left + width + 3, top + height + 3

	def position_port_label(
			self, x, y, normal_x, normal_y, text, routes, occupied_label_boxes):
		if abs(normal_x) >= abs(normal_y):
			preferred_side = "east" if normal_x > 0 else "west"
		else:
			preferred_side = "south" if normal_y > 0 else "north"

		search_distance = max(
			40, min(96, self.port_label_font.measure(text)
					+ self.port_label_font.metrics("linespace")))
		offsets = range(-search_distance, search_distance + 1, 8)
		candidates = []
		sides = (
			("east", "w", lambda distance, offset: (x + distance, y + offset)),
			("west", "e", lambda distance, offset: (x - distance, y + offset)),
			("south", "n", lambda distance, offset: (x + offset, y + distance)),
			("north", "s", lambda distance, offset: (x + offset, y - distance)))
		for side_index, (side, anchor, position) in enumerate(sides):
			for distance in range(8, search_distance + 9, 8):
				for offset in offsets:
					label_x, label_y = position(distance, offset)
					box = self.port_label_box(
						label_x, label_y, text, anchor)
					left, top, right, bottom = box
					gap_x = max(left - x, 0, x - right)
					gap_y = max(top - y, 0, y - bottom)
					movement = (distance - 8) ** 2 + offset ** 2
					candidates.append((
						gap_x ** 2 + gap_y ** 2, movement,
						side != preferred_side, abs(offset), side_index,
						label_x, label_y, anchor, box))
		candidates.sort(key=lambda candidate: candidate[:5])

		for candidate in candidates:
			_, _, _, _, _, label_x, label_y, anchor, box = candidate
			if self.port_label_is_clear(
					box, routes, occupied_label_boxes):
				return label_x, label_y, anchor, box
		for candidate in candidates:
			_, _, _, _, _, label_x, label_y, anchor, box = candidate
			if self.port_label_is_clear(
					box, None, occupied_label_boxes):
				return label_x, label_y, anchor, box
		_, _, _, _, _, label_x, label_y, anchor, box = candidates[0]
		return label_x, label_y, anchor, box

	def label_boxes_overlap(self, first, second):
		return (
			first[0] < second[2] and first[2] > second[0]
			and first[1] < second[3] and first[3] > second[1])

	def port_label_is_clear(self, box, routes, occupied_label_boxes):
		for node in self.nodes.values():
			node_box = (
				node["x"] - node["width"] / 2 - 1,
				node["y"] - node["height"] / 2 - 1,
				node["x"] + node["width"] / 2 + 1,
				node["y"] + node["height"] / 2 + 1)
			if self.label_boxes_overlap(box, node_box):
				return False
		if any(self.label_boxes_overlap(box, other_box)
			   for other_box in occupied_label_boxes):
			return False
		if routes is None:
			return True
		for edge_index, points in enumerate(routes):
			if points is None:
				continue
			padding = max(
				2, self.edge_display_width(self.edges[edge_index]) / 2 + 1)
			expanded_box = (
				box[0] - padding, box[1] - padding,
				box[2] + padding, box[3] + padding)
			for index in range(0, len(points) - 2, 2):
				if self.segment_box_interval(
						*points[index:index + 4], expanded_box) is not None:
					return False
		return True

	def segment_box_interval(self, x1, y1, x2, y2, box):
		left, top, right, bottom = box
		delta_x = x2 - x1
		delta_y = y2 - y1
		minimum = 0
		maximum = 1
		for p, q in (
				(-delta_x, x1 - left), (delta_x, right - x1),
				(-delta_y, y1 - top), (delta_y, bottom - y1)):
			if p == 0:
				if q < 0:
					return None
				continue
			ratio = q / p
			if p < 0:
				if ratio > maximum:
					return None
				minimum = max(minimum, ratio)
			else:
				if ratio < minimum:
					return None
				maximum = min(maximum, ratio)
		return minimum, maximum

	def edge_segments_avoiding_labels(self, points, label_boxes, line_width=1):
		if not label_boxes:
			return [points]
		padding = max(2, line_width / 2 + 1)
		expanded_boxes = [
			(left - padding, top - padding, right + padding, bottom + padding)
			for left, top, right, bottom in label_boxes]
		vertices = list(zip(points[::2], points[1::2]))
		parts = []
		current = []

		def finish_part():
			if len(current) >= 4:
				parts.append(tuple(current))
			current.clear()

		for start, end in zip(vertices, vertices[1:]):
			intervals = []
			for box in expanded_boxes:
				interval = self.segment_box_interval(
					start[0], start[1], end[0], end[1], box)
				if interval is not None:
					intervals.append(interval)
			intervals.sort()
			merged = []
			for interval_start, interval_end in intervals:
				if merged and interval_start <= merged[-1][1]:
					merged[-1] = (
						merged[-1][0], max(merged[-1][1], interval_end))
				else:
					merged.append((interval_start, interval_end))

			visible = []
			position = 0
			for interval_start, interval_end in merged:
				if position < interval_start:
					visible.append((position, interval_start))
				position = max(position, interval_end)
			if position < 1:
				visible.append((position, 1))
			if not visible:
				finish_part()
				continue

			delta_x = end[0] - start[0]
			delta_y = end[1] - start[1]
			for interval_start, interval_end in visible:
				part_start = (
					start[0] + delta_x * interval_start,
					start[1] + delta_y * interval_start)
				part_end = (
					start[0] + delta_x * interval_end,
					start[1] + delta_y * interval_end)
				if current and tuple(current[-2:]) == part_start:
					current.extend(part_end)
				else:
					finish_part()
					current.extend((*part_start, *part_end))
				if interval_end < 1:
					finish_part()
			if visible[-1][1] < 1:
				finish_part()
		finish_part()
		return parts

	def node_port_position(self, node, direction, port, default_indices=None,
						   default_count=None):
		if "position" in port:
			return self.point_on_node_perimeter(node, port["position"])
		ports_key = direction + "s"
		ports = node[ports_key]
		if default_indices is None:
			default_indices = {
				item["id"]: index for index, item in enumerate(ports)}
			default_count = len(ports)
		index = default_indices[port["id"]]
		x = node["x"] + (-node["width"] / 2 if direction == "input"
						 else node["width"] / 2)
		y = node["y"] - node["height"] / 2 + (
			node["height"] * (index + 1) / (default_count + 1))
		return x, y

	def point_on_node_perimeter(self, node, position):
		position %= 1
		if node["shape"] == "oval":
			angle = 2 * math.pi * position
			return (
				node["x"] + node["width"] / 2 * math.cos(angle),
				node["y"] + node["height"] / 2 * math.sin(angle))
		if node["shape"] == "diamond":
			vertices = (
				(node["x"], node["y"] - node["height"] / 2),
				(node["x"] + node["width"] / 2, node["y"]),
				(node["x"], node["y"] + node["height"] / 2),
				(node["x"] - node["width"] / 2, node["y"]))
		else:
			vertices = (
				(node["x"] - node["width"] / 2, node["y"] - node["height"] / 2),
				(node["x"] + node["width"] / 2, node["y"] - node["height"] / 2),
				(node["x"] + node["width"] / 2, node["y"] + node["height"] / 2),
				(node["x"] - node["width"] / 2, node["y"] + node["height"] / 2))
		lengths = [
			math.dist(vertices[index], vertices[(index + 1) % len(vertices)])
			for index in range(len(vertices))]
		distance = position * sum(lengths)
		for index, length in enumerate(lengths):
			start = vertices[index]
			end = vertices[(index + 1) % len(vertices)]
			if distance <= length:
				ratio = distance / length
				return (
					start[0] + (end[0] - start[0]) * ratio,
					start[1] + (end[1] - start[1]) * ratio)
			distance -= length
		return vertices[0]

	def nearest_perimeter_position(self, node, x, y):
		samples = 720
		best_position = 0
		best_distance = float("inf")
		for index in range(samples):
			position = index / samples
			point_x, point_y = self.point_on_node_perimeter(node, position)
			distance = (point_x - x) ** 2 + (point_y - y) ** 2
			if distance < best_distance:
				best_position = position
				best_distance = distance
		return round(best_position, 4) % 1

	def separate_nearby_ports(
			self, node, moved_direction, moved_port,
			minimum_spacing=None, fixed_ports=None):
		if minimum_spacing is None:
			minimum_spacing = getattr(self, "port_spacing", 4)
		fixed_ports = fixed_ports or set()
		moved_position = self.node_port_position(
			node, moved_direction, moved_port)
		ports = [
			(direction, port)
			for direction, port_list in (
				("input", node["inputs"]), ("output", node["outputs"]))
			for port in port_list]
		nearby_ports = []
		for direction, port in ports:
			if (port is moved_port
					or (direction, port["id"]) in fixed_ports):
				continue
			position = self.node_port_position(node, direction, port)
			distance = math.dist(moved_position, position)
			if distance < minimum_spacing:
				nearby_ports.append((distance, direction, port, position))
		if not nearby_ports:
			return False

		sample_count = max(
			720, min(8192, math.ceil(2 * math.pi
									 * max(node["width"], node["height"]))))
		changed = False
		for _, direction, port, old_point in sorted(
				nearby_ports,
				key=lambda item: (item[0], item[1], item[2]["id"])):
			other_points = [
				self.node_port_position(node, other_direction, other_port)
				for other_direction, other_port in ports
				if other_port is not port]
			candidates = []
			for index in range(sample_count):
				position = index / sample_count
				point = self.point_on_node_perimeter(node, position)
				distance_squared = (
					(point[0] - old_point[0]) ** 2
					+ (point[1] - old_point[1]) ** 2)
				candidates.append((distance_squared, index, position, point))
			candidates.sort()
			for _, _, position, point in candidates:
				if all(math.dist(point, other_point) >= minimum_spacing
					   for other_point in other_points):
					port["position"] = position
					changed = True
					break
		return changed

	def settle_ports_after_drag(self, moving_port):
		node_id = moving_port["node"]
		node = self.nodes.get(node_id)
		if node is None:
			return False
		root_key = (moving_port["direction"], moving_port["id"])
		port_entries = [
			(direction, port)
			for direction, ports in (
				("input", node["inputs"]), ("output", node["outputs"]))
			for port in ports]
		port_by_key = {
			(direction, port["id"]): port for direction, port in port_entries}
		root_port = port_by_key.get(root_key)
		if root_port is None:
			return False

		base_spacing = max(10, getattr(self, "port_spacing", 4))
		cascade_spacing = max(15, getattr(self, "port_spacing", 4))

		def positions():
			return {
				(direction, port["id"]): self.node_port_position(
					node, direction, port)
				for direction, port in port_entries}

		before_all = positions()
		self.separate_nearby_ports(
			node, moving_port["direction"], root_port,
			minimum_spacing=base_spacing, fixed_ports={root_key})
		after_initial = positions()
		pending = [
			key for key, position in after_initial.items()
			if position != before_all[key] and key != root_key]
		queued = set(pending)
		settled = {root_key}
		while pending:
			key = pending.pop(0)
			if key in settled:
				continue
			settled.add(key)
			direction, port_id = key
			port = port_by_key[key]
			before_cascade = positions()
			self.separate_nearby_ports(
				node, direction, port,
				minimum_spacing=cascade_spacing,
				fixed_ports=settled)
			after_cascade = positions()
			for changed_key, position in after_cascade.items():
				if (position != before_cascade[changed_key]
						and changed_key not in settled
						and changed_key not in queued):
					pending.append(changed_key)
					queued.add(changed_key)
		return positions() != before_all

	def add_port(self, node_id, direction):
		node = self.nodes[node_id]
		if node.get("kind") == "source" and direction != "output":
			return False
		ports = node[direction + "s"]
		prefix = "E" if direction == "input" else "S"
		port_id = max((port["id"] for port in ports), default=0) + 1
		ports.append({
			"id": port_id, "name": f"{prefix}{port_id}", "connector": ""})
		self.is_dirty = True
		self.redraw_node(node_id)
		return True

	def add_selected_port(self, direction):
		if self.selected_node not in self.nodes:
			self.status_label.config(text="Sélectionnez d'abord un objet.")
			return
		if not self.add_port(self.selected_node, direction):
			self.status_label.config(
				text="Une source ne peut avoir que des ports de sortie.")
			return
		label = "Entrée" if direction == "input" else "Sortie"
		self.status_label.config(
			text=f"{label} créée sur {self.nodes[self.selected_node]['name']}.")

	def toggle_source(self, node_id):
		node = self.nodes.get(node_id)
		if node is None or node.get("kind") != "source":
			return
		node["source_on"] = not node.get("source_on", False)
		self.is_dirty = True
		self.redraw_node(node_id)
		state = "ON" if node["source_on"] else "OFF"
		self.status_label.config(
			text=f"{node['name']} : {state}.")

	def add_selected_port_shortcut(self, direction, event):
		return self.run_shortcut(
			event, lambda: self.add_selected_port(direction), shift_only=True)

	def toggle_selected_node_lock_shortcut(self, event):
		return self.run_shortcut(
			event, self.toggle_selected_node_lock, shift_only=True)

	def toggle_selected_logical_display_shortcut(self, event):
		return self.run_shortcut(
			event, self.toggle_selected_logical_display, shift_only=True)

	def toggle_selected_logical_display(self):
		if self.selected_node not in self.nodes:
			self.status_label.config(text="Sélectionnez d'abord un objet.")
			return
		node = self.nodes[self.selected_node]
		if not node.get("distribution_matrix", False):
			self.status_label.config(
				text="Activez « Matrice de distribution » pour utiliser l'affichage logique.")
			return
		node["logical_display"] = not node.get("logical_display", False)
		self.redraw_node(self.selected_node)
		self.is_dirty = True
		state = "activé" if node["logical_display"] else "désactivé"
		self.status_label.config(text=f"Affichage logique {state}.")

	def toggle_selected_node_lock(self):
		if self.selected_node not in self.nodes:
			self.status_label.config(text="Sélectionnez d'abord un objet.")
			return
		self.toggle_node_lock(self.selected_node)

	def toggle_node_lock(self, node_id):
		node = self.nodes.get(node_id)
		if node is None:
			return
		node["locked"] = not node.get("locked", False)
		self.is_dirty = True
		self.redraw_node(node_id)
		state = "indéplaçable" if node["locked"] else "déplaçable"
		self.status_label.config(text=f"Objet rendu {state}.")

	def run_shortcut(self, event, command, shift_only=False):
		if shift_only and event.state & 0x0004:
			return "break"
		focused_widget = self.root.focus_get()
		if focused_widget is not None and focused_widget.winfo_class() in (
				"Entry", "TEntry", "Spinbox", "TSpinbox", "TCombobox", "Text",
				"Listbox"):
			return "break"
		command()
		return "break"

	def redraw_node(self, node_id):
		node = self.nodes[node_id]
		self.constrain_node_to_canvas(node)
		self.canvas.delete(node["shape_item"])
		self.canvas.delete(node["text"])
		self.draw_node(node_id, node["x"], node["y"])
		self.draw_edges()
		if self.selected_node == node_id:
			self.draw_resize_handles()

	def draw_resize_handles(self):
		self.canvas.delete("resize-handle")
		if self.selected_node is None:
			return
		node_id = self.selected_node
		node = self.nodes[node_id]
		if node.get("kind") == "source":
			return
		half_width = node["width"] / 2
		half_height = node["height"] / 2
		if node["shape"] == "diamond":
			handles = (
				("n", node["x"], node["y"] - half_height),
				("e", node["x"] + half_width, node["y"]),
				("s", node["x"], node["y"] + half_height),
				("w", node["x"] - half_width, node["y"]))
		else:
			handles = (
				("nw", node["x"] - half_width, node["y"] - half_height),
				("ne", node["x"] + half_width, node["y"] - half_height),
				("se", node["x"] + half_width, node["y"] + half_height),
				("sw", node["x"] - half_width, node["y"] + half_height))
		for corner, x, y in handles:
			self.canvas.create_rectangle(
				x - 5, y - 5, x + 5, y + 5,
				fill="white", outline="#e08b24", width=2,
				tags=("resize-handle", f"node:{node_id}",
					  f"resize:{node_id}:{corner}"))

	def new_graph(self):
		if not self.confirm_save_changes(
				"Voulez-vous enregistrer le schéma actuel avant d'en créer un nouveau ?"):
			return
		self.canvas.delete("all")
		self.nodes = {}
		self.edges = []
		self.next_id = 1
		self.connecting = False
		self.connection_start = None
		self.drag_node = None
		self.last_pos = None
		self.moving_port = None
		self.port_drag_moved = False
		self.selected_node = None
		self.resizing_node = None
		self.resize_corner = None
		self.resize_anchor = None
		self.current_json_path = None
		self.canvas.config(cursor="")
		self.add_node()
		self.is_dirty = False
		self.status_label.config(text="")
		self.refresh_object_list()
		self.refresh_edge_list()

	def save_graph(self):
		path = self.current_json_path
		if not path:
			path = filedialog.asksaveasfilename(
				parent=self.root, title="Enregistrer le graphe",
				initialdir=str(self.projects_directory),
				defaultextension=".json",
				filetypes=(("Fichiers JSON", "*.json"), ("Tous les fichiers", "*.*")))
			if not path:
				return False
		if not self.path_is_within_directory(path, self.projects_directory):
			messagebox.showerror(
				"Emplacement invalide",
				"Les projets doivent être enregistrés dans le dossier projects.",
				parent=self.root)
			return False

		nodes = []
		for node_id, node in self.nodes.items():
			nodes.append({
				"id": node_id, "name": node["name"], "x": node["x"], "y": node["y"],
				"color": node["color"], "shape": node["shape"],
				"width": node["width"], "height": node["height"],
				"inputs": node["inputs"], "outputs": node["outputs"],
				"outline_color": node["outline_color"],
				"text_color": node["text_color"], "text_size": node["text_size"],
				"text_font": node["text_font"],
				"distribution_matrix": node["distribution_matrix"],
				"locked": node["locked"],
				"logical_functions": node["logical_functions"],
				"logical_display": node["logical_display"],
				"kind": node["kind"],
				"source_number": node["source_number"],
				"source_on": node["source_on"],
				"source_connection_type": node["source_connection_type"]})
		data = {"version": 10, "nodes": nodes, "edges": self.edges}
		try:
			with open(path, "w", encoding="utf-8") as save_file:
				json.dump(data, save_file, ensure_ascii=False, indent=2)
		except OSError as error:
			messagebox.showerror("Erreur de sauvegarde", str(error), parent=self.root)
			return False
		self.current_json_path = path
		self.is_dirty = False
		messagebox.showinfo("Sauvegarde", "Le graphe a été enregistré.", parent=self.root)
		return True

	def export_png(self):
		initial_file = self.default_png_filename()
		path = filedialog.asksaveasfilename(
			parent=self.root, title="Exporter le schéma en PNG",
			initialdir=str(self.extracts_directory),
			initialfile=initial_file,
			defaultextension=".png",
			filetypes=(("Images PNG", "*.png"), ("Tous les fichiers", "*.*")))
		if not path:
			return
		if not self.path_is_within_directory(path, self.extracts_directory):
			messagebox.showerror(
				"Emplacement invalide",
				"Les images doivent être enregistrées dans le dossier extracts.",
				parent=self.root)
			return
		try:
			self.render_png(path)
		except (OSError, ValueError) as error:
			messagebox.showerror("Erreur d'export", str(error), parent=self.root)
			return
		messagebox.showinfo("Export PNG", "Le schéma a été exporté.", parent=self.root)

	def default_png_filename(self):
		if self.current_json_path:
			return f"{Path(self.current_json_path).stem}.png"
		used_numbers = []
		for path in self.extracts_directory.iterdir():
			if not path.is_file() or path.suffix.lower() != ".png":
				continue
			match = re.fullmatch(r"COCO_(\d+)", path.stem, re.IGNORECASE)
			if match:
				used_numbers.append(int(match.group(1)))
		return f"COCO_{max(used_numbers, default=-1) + 1}.png"

	def render_png(self, path):
		width, height = self.canvas.winfo_width(), self.canvas.winfo_height()
		if width < 1 or height < 1:
			raise ValueError("La zone de dessin n'a pas de taille valide.")
		self.canvas.itemconfigure("resize-handle", state="hidden")
		self.canvas.update_idletasks()
		try:
			pixels = self.capture_canvas_pixels(width, height)
		finally:
			if self.selected_node in self.nodes:
				self.canvas.itemconfigure("resize-handle", state="normal")
		self.write_png(path, width, height, pixels)

	def capture_canvas_pixels(self, width, height):
		if not hasattr(ctypes, "WinDLL"):
			raise OSError("L'export PNG par capture est disponible sous Windows.")

		from ctypes import wintypes

		class BitmapInfoHeader(ctypes.Structure):
			_fields_ = [
				("biSize", wintypes.DWORD), ("biWidth", wintypes.LONG),
				("biHeight", wintypes.LONG), ("biPlanes", wintypes.WORD),
				("biBitCount", wintypes.WORD), ("biCompression", wintypes.DWORD),
				("biSizeImage", wintypes.DWORD), ("biXPelsPerMeter", wintypes.LONG),
				("biYPelsPerMeter", wintypes.LONG), ("biClrUsed", wintypes.DWORD),
				("biClrImportant", wintypes.DWORD)]

		class RGBQuad(ctypes.Structure):
			_fields_ = [
				("rgbBlue", wintypes.BYTE), ("rgbGreen", wintypes.BYTE),
				("rgbRed", wintypes.BYTE), ("rgbReserved", wintypes.BYTE)]

		class BitmapInfo(ctypes.Structure):
			_fields_ = [("bmiHeader", BitmapInfoHeader), ("bmiColors", RGBQuad * 1)]

		user32 = ctypes.WinDLL("user32", use_last_error=True)
		gdi32 = ctypes.WinDLL("gdi32", use_last_error=True)
		handle_type = ctypes.c_void_p
		user32.GetDC.argtypes = [handle_type]
		user32.GetDC.restype = handle_type
		user32.ReleaseDC.argtypes = [handle_type, handle_type]
		gdi32.CreateCompatibleDC.argtypes = [handle_type]
		gdi32.CreateCompatibleDC.restype = handle_type
		gdi32.CreateCompatibleBitmap.argtypes = [
			handle_type, ctypes.c_int, ctypes.c_int]
		gdi32.CreateCompatibleBitmap.restype = handle_type
		gdi32.SelectObject.argtypes = [handle_type, handle_type]
		gdi32.SelectObject.restype = handle_type
		gdi32.BitBlt.argtypes = [
			handle_type, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
			handle_type, ctypes.c_int, ctypes.c_int, wintypes.DWORD]
		gdi32.GetDIBits.argtypes = [
			handle_type, handle_type, wintypes.UINT, wintypes.UINT, handle_type,
			ctypes.POINTER(BitmapInfo), wintypes.UINT]
		gdi32.DeleteObject.argtypes = [handle_type]
		gdi32.DeleteDC.argtypes = [handle_type]

		window_handle = handle_type(self.canvas.winfo_id())
		source_dc = user32.GetDC(window_handle)
		if not source_dc:
			raise ctypes.WinError(ctypes.get_last_error())
		memory_dc = None
		bitmap = None
		previous_object = None
		try:
			memory_dc = gdi32.CreateCompatibleDC(source_dc)
			if not memory_dc:
				raise ctypes.WinError(ctypes.get_last_error())
			bitmap = gdi32.CreateCompatibleBitmap(source_dc, width, height)
			if not bitmap:
				raise ctypes.WinError(ctypes.get_last_error())
			previous_object = gdi32.SelectObject(memory_dc, bitmap)
			if not previous_object:
				raise ctypes.WinError(ctypes.get_last_error())
			if not gdi32.BitBlt(
					memory_dc, 0, 0, width, height, source_dc, 0, 0, 0x00CC0020):
				raise ctypes.WinError(ctypes.get_last_error())
			gdi32.SelectObject(memory_dc, previous_object)
			previous_object = None

			info = BitmapInfo()
			info.bmiHeader = BitmapInfoHeader(
				ctypes.sizeof(BitmapInfoHeader), width, -height, 1, 32, 0,
				width * height * 4, 0, 0, 0, 0)
			bgra = (ctypes.c_ubyte * (width * height * 4))()
			lines = gdi32.GetDIBits(
				memory_dc, bitmap, 0, height, ctypes.byref(bgra),
				ctypes.byref(info), 0)
			if lines != height:
				raise ctypes.WinError(ctypes.get_last_error())
			return bytes(bgra)
		finally:
			if previous_object:
				gdi32.SelectObject(memory_dc, previous_object)
			if bitmap:
				gdi32.DeleteObject(bitmap)
			if memory_dc:
				gdi32.DeleteDC(memory_dc)
			user32.ReleaseDC(window_handle, source_dc)

	def write_png(self, path, width, height, bgra):
		scanlines = bytearray()
		row_bytes = width * 4
		for row_index in range(height):
			row_start = row_index * row_bytes
			row = bgra[row_start:row_start + row_bytes]
			rgb = bytearray(width * 3)
			rgb[0::3] = row[2::4]
			rgb[1::3] = row[1::4]
			rgb[2::3] = row[0::4]
			scanlines.append(0)
			scanlines.extend(rgb)

		def chunk(chunk_type, data):
			return (struct.pack(">I", len(data)) + chunk_type + data
					+ struct.pack(">I", zlib.crc32(chunk_type + data) & 0xffffffff))

		with open(path, "wb") as png_file:
			png_file.write(b"\x89PNG\r\n\x1a\n")
			png_file.write(chunk(
				b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)))
			png_file.write(chunk(b"IDAT", zlib.compress(bytes(scanlines))))
			png_file.write(chunk(b"IEND", b""))

	def path_is_within_directory(self, path, directory):
		try:
			Path(path).resolve().relative_to(directory.resolve())
		except (OSError, ValueError):
			return False
		return True

	def project_relative_path(self, path):
		return Path(path).relative_to(self.projects_directory).as_posix()

	def available_graph_files(self, by_open_history=False):
		graph_files = sorted(
			(path for path in self.projects_directory.rglob("*")
			 if (path.is_file() and path.suffix.casefold() == ".json"
				 and self.path_is_within_directory(
					 path, self.projects_directory))),
			key=lambda path: self.project_relative_path(path).casefold())
		if by_open_history:
			history_order = {
				name.casefold(): index for index, name in enumerate(self.load_history)}
			graph_files.sort(key=lambda path: (
				history_order.get(
					self.project_relative_path(path).casefold(),
					history_order.get(path.name.casefold(), len(history_order))),
				self.project_relative_path(path).casefold()))
		return graph_files

	def partition_graph_files_by_history(self, graph_files):
		history_names = {name.casefold() for name in self.load_history}
		opened_files = []
		unopened_files = []
		for graph_file in graph_files:
			relative_name = self.project_relative_path(graph_file).casefold()
			if (relative_name in history_names
					or graph_file.name.casefold() in history_names):
				opened_files.append(graph_file)
			else:
				unopened_files.append(graph_file)
		return opened_files, unopened_files

	def refresh_load_menu(self):
		if not hasattr(self, "load_menu"):
			return
		state = "normal" if self.available_graph_files() else "disabled"
		self.load_menu.entryconfigure("Charger...", state=state)

	def load_graph(self, position_at_pointer=False):
		graph_files = self.available_graph_files()
		if not graph_files:
			self.refresh_load_menu()
			messagebox.showinfo(
				"Charger un graphe", "Aucun fichier JSON à charger.",
				parent=self.root)
			return

		window = tk.Toplevel(self.root)
		window.title("Charger un graphe")
		window.geometry("480x360")
		window.transient(self.root)
		content = ttk.Frame(window, padding=10)
		content.pack(fill="both", expand=True)
		ttk.Label(content, text="Sélectionnez un fichier à charger :").pack(
			anchor="w", pady=(0, 6))
		history_var = tk.BooleanVar(
			window, value=self.history_order_enabled)

		def update_history_setting():
			enabled = history_var.get()
			if not self.save_history_order_setting(enabled, window):
				history_var.set(self.history_order_enabled)
				return
			refresh_file_list()

		ttk.Checkbutton(
			content, text="Historique", variable=history_var,
			command=update_history_setting
		).pack(anchor="w", pady=(0, 6))
		list_frame = ttk.Frame(content)
		list_frame.pack(fill="both", expand=True)
		file_list = tk.Listbox(list_frame, exportselection=False)
		scrollbar = ttk.Scrollbar(
			list_frame, orient="vertical", command=file_list.yview)
		file_list.configure(yscrollcommand=scrollbar.set)
		file_list.pack(side="left", fill="both", expand=True)
		scrollbar.pack(side="right", fill="y")
		displayed_files = []

		def refresh_file_list():
			selected = file_list.curselection()
			selected_path = (
				displayed_files[selected[0]] if selected else None)
			file_list.delete(0, tk.END)
			graph_files[:] = self.available_graph_files(history_var.get())
			displayed_files.clear()
			if history_var.get():
				opened_files, unopened_files = (
					self.partition_graph_files_by_history(graph_files))
				if opened_files and unopened_files:
					displayed_files.extend(opened_files)
					displayed_files.append(None)
					displayed_files.extend(unopened_files)
				else:
					displayed_files.extend(graph_files)
			else:
				displayed_files.extend(graph_files)
			for graph_file in displayed_files:
				if graph_file is None:
					file_list.insert(
						tk.END, "----- Fichiers jamais ouverts -----")
				else:
					file_list.insert(
						tk.END, self.project_relative_path(graph_file))
			if graph_files:
				first_file_index = next(
					index for index, graph_file in enumerate(displayed_files)
					if graph_file is not None)
				selected_index = next(
					(index for index, graph_file in enumerate(displayed_files)
					 if graph_file is not None and graph_file == selected_path),
					first_file_index)
				file_list.selection_set(selected_index)
				file_list.activate(selected_index)

		refresh_file_list()
		file_list.focus_set()

		def open_selected(_event=None):
			selection = file_list.curselection()
			if not selection:
				return
			path = displayed_files[selection[0]]
			if path is None:
				return
			window.destroy()
			self.load_graph_file(path)

		buttons = ttk.Frame(content)
		buttons.pack(fill="x", pady=(8, 0))
		ttk.Button(
			buttons, text="Annuler", command=window.destroy
		).pack(side="right")
		ttk.Button(
			buttons, text="Charger", command=open_selected
		).pack(side="right", padx=(0, 8))
		file_list.bind("<Double-Button-1>", open_selected)
		window.bind("<Return>", open_selected)
		window.bind("<Escape>", lambda _event: window.destroy())
		if position_at_pointer:
			self.position_window_at_pointer(window, *self.root.winfo_pointerxy())
		window.grab_set()

	def load_graph_file(self, path):
		if not self.path_is_within_directory(path, self.projects_directory):
			messagebox.showerror(
				"Emplacement invalide",
				"Les projets doivent être chargés depuis le dossier projects.",
				parent=self.root)
			return
		try:
			with open(path, "r", encoding="utf-8") as load_file:
				data = json.load(load_file)
			nodes, edges = self.validate_graph(data)
		except (OSError, UnicodeError, json.JSONDecodeError, ValueError) as error:
			messagebox.showerror("Erreur de chargement", str(error), parent=self.root)
			return

		if not self.confirm_save_changes(
				"Voulez-vous enregistrer le schéma actuel avant de le remplacer ?"):
			return

		self.canvas.delete("all")
		self.nodes = {}
		self.edges = edges
		self.connecting = False
		self.connection_start = None
		self.drag_node = None
		self.last_pos = None
		self.moving_port = None
		self.port_drag_moved = False
		self.selected_node = None
		self.resizing_node = None
		self.resize_corner = None
		self.resize_anchor = None
		self.canvas.config(cursor="")
		for node in nodes:
			self.create_node(
				node["id"], node["name"], node["x"], node["y"],
				node["color"], node["shape"], node["width"], node["height"],
				node["inputs"], node["outputs"], node["outline_color"],
				node["text_color"], node["text_size"], node["text_font"],
				distribution_matrix=node["distribution_matrix"],
				locked=node["locked"],
				logical_functions=node["logical_functions"],
				logical_display=node["logical_display"],
				kind=node["kind"],
				source_number=node["source_number"],
				source_on=node["source_on"],
				source_connection_type=node["source_connection_type"])
		self.next_id = max(self.nodes, default=0) + 1
		self.current_json_path = str(path)
		self.is_dirty = False
		self.draw_edges()
		self.refresh_object_list()
		filename = self.project_relative_path(path)
		self.load_history = [filename] + [
			name for name in self.load_history
			if name.casefold() != filename.casefold()]
		self.save_app_settings({
			"connectors": self.connectors,
			"connection_types": self.connection_types,
			"ask_connection_type": self.ask_connection_type,
			"port_spacing": self.port_spacing,
			"link_spacing": self.link_spacing,
			"legend_only_displayed": self.legend_only_displayed}, self.root)
		messagebox.showinfo("Chargement", "Le graphe a été chargé.", parent=self.root)

	def validate_graph(self, data):
		if (not isinstance(data, dict) or type(data.get("version")) is not int
				or data["version"] not in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)):
			raise ValueError("Format de fichier non reconnu.")
		version = data["version"]
		raw_nodes = data.get("nodes")
		raw_edges = data.get("edges")
		if not isinstance(raw_nodes, list) or not isinstance(raw_edges, list):
			raise ValueError("Le fichier ne contient pas de liste valide d'objets et de connexions.")

		nodes = []
		node_ids = set()
		source_numbers = set()
		for node in raw_nodes:
			if not isinstance(node, dict):
				raise ValueError("Un objet du fichier est invalide.")
			node_id, name, x, y = (node.get("id"), node.get("name"),
								   node.get("x"), node.get("y"))
			color = node.get("color", "#dcecff")
			shape = node.get("shape", "oval")
			default_width, default_height = self.default_node_size(shape)
			width = node.get("width", default_width)
			height = node.get("height", default_height)
			outline_color = node.get("outline_color", "#3874b7")
			text_color = node.get("text_color", "#000000")
			text_size = node.get("text_size", 10)
			text_font = node.get("text_font", "Arial")
			distribution_matrix = node.get("distribution_matrix", False)
			locked = node.get("locked", False)
			logical_display = node.get("logical_display", False)
			kind = node.get("kind", "object")
			source_number = node.get("source_number", 0)
			source_on = node.get("source_on", False)
			source_connection_type = node.get("source_connection_type", "")
			try:
				valid_coordinates = (type(x) in (int, float) and math.isfinite(x)
									 and type(y) in (int, float) and math.isfinite(y))
			except OverflowError:
				valid_coordinates = False
			if (type(node_id) is not int or node_id < 1 or node_id in node_ids
					or not isinstance(name, str) or not name.strip()
					or not valid_coordinates or not isinstance(color, str)
					or not re.fullmatch(r"#[0-9a-fA-F]{6}", color)
					or shape not in ("oval", "rectangle", "diamond")
					or type(width) is not int or not 20 <= width <= 500
					or type(height) is not int or not 20 <= height <= 500
					or version >= 2 and ("color" not in node or "shape" not in node)
					or version >= 3 and ("width" not in node or "height" not in node)
					or version >= 10 and any(key not in node for key in (
						"kind", "source_number", "source_on",
						"source_connection_type"))):
				raise ValueError("Un objet du fichier contient des données invalides.")
			inputs = self.validate_ports(
				node.get("inputs", []), require_connector=version >= 9)
			outputs = self.validate_ports(
				node.get("outputs", []), require_connector=version >= 9)
			logical_functions = self.validate_logical_functions(
				node.get("logical_functions", []), inputs, outputs)
			if version >= 4 and ("inputs" not in node or "outputs" not in node):
				raise ValueError("Les ports d'un objet sont absents du fichier.")
			if (not isinstance(outline_color, str)
					or not re.fullmatch(r"#[0-9a-fA-F]{6}", outline_color)
					or not isinstance(text_color, str)
					or not re.fullmatch(r"#[0-9a-fA-F]{6}", text_color)
					or type(text_size) is not int or not 6 <= text_size <= 72
					or not isinstance(text_font, str) or not text_font.strip()
					or len(text_font) > 100
					or version >= 5 and any(key not in node for key in (
						"outline_color", "text_color", "text_size", "text_font"))):
				raise ValueError("Les paramètres de bordure ou de texte sont invalides.")
			if type(distribution_matrix) is not bool:
				raise ValueError("Le paramètre Matrice de distribution est invalide.")
			if type(locked) is not bool:
				raise ValueError("L'état de déplacement de l'objet est invalide.")
			if type(logical_display) is not bool:
				raise ValueError("L'affichage logique de l'objet est invalide.")
			if (kind not in ("object", "source")
					or type(source_number) is not int
					or type(source_on) is not bool
					or not isinstance(source_connection_type, str)
					or len(source_connection_type) > 100):
				raise ValueError("Le type ou l'état d'une source est invalide.")
			if kind == "source":
				if (shape != "oval" or width != 20 or height != 20 or inputs
						or source_number < 1
						or source_number in source_numbers):
					raise ValueError("Les paramètres de la source sont invalides.")
				source_numbers.add(source_number)
			elif (source_number != 0 or source_on or source_connection_type):
				raise ValueError("Un objet standard contient des paramètres de source.")
			node_ids.add(node_id)
			nodes.append({
				"id": node_id, "name": name, "x": x, "y": y,
				"color": color, "shape": shape, "width": width, "height": height,
				"inputs": inputs, "outputs": outputs,
				"outline_color": outline_color, "text_color": text_color,
				"text_size": text_size, "text_font": text_font,
				"distribution_matrix": distribution_matrix, "locked": locked,
				"logical_functions": logical_functions,
				"logical_display": logical_display, "kind": kind,
				"source_number": source_number, "source_on": source_on,
				"source_connection_type": source_connection_type})
		nodes_by_id = {node["id"]: node for node in nodes}

		edges = []
		for edge in raw_edges:
			if version == 1 and isinstance(edge, list) and len(edge) == 2:
				source_node, target_node = edge
				color, style = "#617386", "solid"
			elif version in (2, 3) and isinstance(edge, dict):
				source_node, target_node = edge.get("source"), edge.get("target")
				color, style = edge.get("color"), edge.get("style")
			elif version >= 4 and isinstance(edge, dict):
				source, target = edge.get("source"), edge.get("target")
				color, style = edge.get("color"), edge.get("style")
			else:
				raise ValueError("Une connexion du fichier est invalide.")
			data_type = edge.get("data_type", "") if isinstance(edge, dict) else ""
			input_connector = (
				edge.get("input_connector", "") if isinstance(edge, dict) else "")
			output_connector = (
				edge.get("output_connector", "") if isinstance(edge, dict) else "")
			connection_type_name = (
				edge.get("connection_type", "") if isinstance(edge, dict) else "")
			if not isinstance(color, str) or not re.fullmatch(r"#[0-9a-fA-F]{6}", color) \
					or style not in ("solid", "dash", "dot", "alternate"):
				raise ValueError("Une connexion du fichier est invalide.")
			if (version >= 7 and any(key not in edge for key in (
					"data_type", "input_connector", "output_connector"))
					or any(not isinstance(value, str) or len(value) > 100
						   for value in (data_type, input_connector, output_connector))):
				raise ValueError("Les paramètres d'une connexion sont invalides.")
			if (version >= 8 and "connection_type" not in edge
					or not isinstance(connection_type_name, str)
					or len(connection_type_name) > 100):
				raise ValueError("Le type d'une connexion est invalide.")
			if version < 4:
				if (type(source_node) is not int or type(target_node) is not int
						or source_node not in node_ids or target_node not in node_ids
						or source_node == target_node):
					raise ValueError("Une connexion du fichier est invalide.")
				source_ports = nodes_by_id[source_node]["outputs"]
				target_ports = nodes_by_id[target_node]["inputs"]
				if not source_ports:
					source_ports.append({
						"id": 1, "name": "S1", "connector": ""})
				if not target_ports:
					target_ports.append({
						"id": 1, "name": "E1", "connector": ""})
				source = {"node": source_node, "port": source_ports[0]["id"]}
				target = {"node": target_node, "port": target_ports[0]["id"]}
			elif (not self.valid_endpoint(source, nodes_by_id, "outputs")
					or not self.valid_endpoint(target, nodes_by_id, "inputs")
					or source["node"] == target["node"]):
				raise ValueError("Une connexion doit relier une sortie à une entrée.")
			if version < 8:
				connection_type_name = ""
				color = "#000000"
			else:
				connection_type = next(
					(item for item in self.connection_types
					 if item["name"] == connection_type_name), None)
				if connection_type is not None:
					color = connection_type["color"] or "#000000"
					style = connection_type["style"] or "solid"
					data_type = connection_type["data_type"]
			edges.append({
				"source": source, "target": target, "color": color, "style": style,
				"data_type": data_type, "input_connector": input_connector,
				"output_connector": output_connector,
				"connection_type": connection_type_name})
		return nodes, edges

	def validate_ports(self, ports, require_connector=False):
		if not isinstance(ports, list):
			raise ValueError("La liste des ports d'un objet est invalide.")
		validated = []
		port_ids = set()
		for port in ports:
			if (not isinstance(port, dict) or type(port.get("id")) is not int
					or port["id"] < 1 or port["id"] in port_ids
					or not isinstance(port.get("name"), str) or not port["name"].strip()):
				raise ValueError("Un port d'objet contient des données invalides.")
			if require_connector and "connector" not in port:
				raise ValueError("Un port ne contient pas son type de connecteur.")
			connector = port.get("connector", "")
			if not isinstance(connector, str) or len(connector) > 100:
				raise ValueError("Le type de connecteur d'un port est invalide.")
			port_ids.add(port["id"])
			validated_port = {
				"id": port["id"], "name": port["name"],
				"connector": connector}
			if "position" in port:
				position = port["position"]
				try:
					valid_position = (
						type(position) in (int, float)
						and math.isfinite(position) and 0 <= position < 1)
				except OverflowError:
					valid_position = False
				if not valid_position:
					raise ValueError("La position d'un port est invalide.")
				validated_port["position"] = float(position)
			validated.append(validated_port)
		return validated

	def validate_logical_functions(self, functions, inputs, outputs):
		if not isinstance(functions, list):
			raise ValueError("La liste des fonctions logiques est invalide.")
		validated = []
		for function in functions:
			if not isinstance(function, dict):
				raise ValueError("Une fonction logique est invalide.")
			direction = function.get("source_direction")
			source_port = function.get("source_port")
			opposites = function.get("opposites")
			source_ports = inputs if direction == "input" else outputs
			opposite_ports = outputs if direction == "input" else inputs
			valid_source_ids = {port["id"] for port in source_ports}
			valid_opposite_ids = {port["id"] for port in opposite_ports}
			if (direction not in ("input", "output")
					or type(source_port) is not int
					or source_port not in valid_source_ids
					or not isinstance(opposites, list)
					or not 2 <= len(opposites) <= len(valid_opposite_ids)):
				raise ValueError("Les ports d'une fonction logique sont invalides.")

			seen_opposite_ids = set()
			validated_opposites = []
			for index, opposite in enumerate(opposites):
				if not isinstance(opposite, dict):
					raise ValueError("Un port opposé est invalide.")
				port_id = opposite.get("port")
				operator = opposite.get("operator")
				if (type(port_id) is not int
						or port_id not in valid_opposite_ids
						or port_id in seen_opposite_ids
						or operator not in ("", "&", "|")
						or (index < len(opposites) - 1 and operator == "")
						or (index == len(opposites) - 1 and operator != "")):
					raise ValueError("Les ports ou opérateurs d'une fonction logique sont invalides.")
				seen_opposite_ids.add(port_id)
				validated_opposites.append({
					"port": port_id, "operator": operator})
			active_case = function.get("active_case", 0)
			case_count = len(self.logical_function_cases({
				"opposites": validated_opposites}))
			if type(active_case) is not int or not 0 <= active_case < case_count:
				raise ValueError("Le cas actif d'une fonction logique est invalide.")
			validated.append({
				"source_direction": direction, "source_port": source_port,
				"opposites": validated_opposites,
				"active_case": active_case})
		return validated

	def logical_function_cases(self, function):
		cases = []
		current_case = []
		for opposite in function["opposites"]:
			current_case.append(opposite["port"])
			if opposite["operator"] == "|":
				cases.append(current_case)
				current_case = []
		if current_case:
			cases.append(current_case)
		return cases

	def prune_logical_functions(self, node):
		valid_port_ids = {
			"input": {port["id"] for port in node["inputs"]},
			"output": {port["id"] for port in node["outputs"]}}
		node["logical_functions"] = [
			function for function in node.get("logical_functions", [])
			if (function["source_port"]
				in valid_port_ids[function["source_direction"]]
				and all(
					opposite["port"] in valid_port_ids[
						"output" if function["source_direction"] == "input"
						else "input"]
					for opposite in function["opposites"]))]

	@staticmethod
	def associated_logical_ports(functions):
		associated = set()
		for function in functions:
			direction = function["source_direction"]
			associated.add((direction, function["source_port"]))
			opposite_direction = (
				"output" if direction == "input" else "input")
			associated.update(
				(opposite_direction, opposite["port"])
				for opposite in function["opposites"])
		return associated

	def valid_endpoint(self, endpoint, nodes_by_id, direction):
		if not isinstance(endpoint, dict):
			return False
		node_id, port_id = endpoint.get("node"), endpoint.get("port")
		if (type(node_id) is not int or type(port_id) is not int
				or node_id not in nodes_by_id):
			return False
		return any(port["id"] == port_id for port in nodes_by_id[node_id][direction])

	def close_application(self):
		if not self.confirm_save_changes(
				"Voulez-vous enregistrer le schéma avant de quitter ?"):
			return
		self.root.destroy()

	def force_close_application(self):
		self.root.destroy()

	def confirm_save_changes(self, prompt):
		if not self.is_dirty:
			return True
		should_save = messagebox.askyesnocancel(
			"Modifications non enregistrées", prompt, parent=self.root)
		if should_save is None:
			return False
		if should_save and not self.save_graph():
			return False
		return True

	def show_user_manual(self):
		window = tk.Toplevel(self.root)
		window.title("Manuel utilisateur")
		window.geometry("640x560")
		window.transient(self.root)
		text_frame = tk.Frame(window, padx=8, pady=8)
		text_frame.pack(fill="both", expand=True)
		scrollbar = tk.Scrollbar(text_frame)
		scrollbar.pack(side="right", fill="y")
		manual = tk.Text(
			text_frame, wrap="word", padx=12, pady=12,
			yscrollcommand=scrollbar.set)
		manual.pack(side="left", fill="both", expand=True)
		scrollbar.config(command=manual.yview)
		manual.insert("1.0", """MANUEL UTILISATEUR

CRÉER ET DÉPLACER DES OBJETS
• Menu Création > Nouvel objet pour créer un objet.
• Clic molette dans la zone de dessin pour créer un objet à cet emplacement.
• Shift+clic molette crée une source de 20 × 20 px, initialement OFF (noire).
  Un clic droit la bascule ON (rouge) ou OFF. Double-cliquez dessus pour
  modifier son nom et le type de données qu'elle envoie.
• Glissez un objet avec le bouton gauche pour le déplacer.
• Sélectionnez un objet, maintenez Alt et glissez un port pour le déplacer sur son contour.
• Cliquez sur un objet pour le sélectionner. Maintenez Ctrl et glissez une poignée d'angle pour le redimensionner.
• Appuyez sur Suppr pour supprimer l'objet sélectionné et ses liaisons.

MODIFIER UN OBJET OU UNE LIAISON
• Double-cliquez sur un objet : l'onglet I/O liste d'abord ses entrées puis ses sorties et permet de modifier leur nom et leur type de connecteur, ou de supprimer un port avec son bouton « X ». L'onglet Paramètres généraux contient le nom, la forme, les couleurs, la police et la taille du texte de l'objet.
• Pour une source, le double-clic permet de modifier son nom et de choisir le
  type de données envoyé parmi les types de connexion configurés. Ses liaisons
  sortantes héritent de ce type.
• Dans l'onglet « Comportement », cochez « Matrice de distribution » pour
  afficher l'onglet « Comportement Logique ». Cliquez sur « Nouveau » pour
  associer un port de l'objet à au moins deux ports opposés et choisir « & »
  (ET) ou « | » (OU) entre eux. Double-cliquez sur une fonction de la liste
  pour la modifier.
• Une fois « Matrice de distribution » cochée, l'option « Affichage logique »
  apparaît dans l'onglet « Comportement ». Elle peut aussi être basculée avec
  Shift+L sur l'objet sélectionné. Les ET affichent toutes leurs liaisons ; un
  clic droit sur le port source fait défiler les cas possibles d'un OU. Les
  coins rouges des objets indéplaçables restent visibles.
• Clic droit sur un objet > « Rendre indéplaçable », ou sélectionnez-le et
  appuyez sur Shift+P. Les triangles rouges indiquent les objets verrouillés.
• Double-cliquez sur une liaison pour lui affecter un type de connexion unique ou choisir « Aucun » ; la couleur, le trait et les données viennent du type.
• Menu Paramètres > Paramètres de l'application (Ctrl+P) pour modifier les types de connexion dans le tableau : modifiez le nom, la couleur, l'épaisseur (boutons « ^ » et « v »), le style et les données transportées. Un nouveau type a une épaisseur de 2 px. Utilisez les boutons « ^ » et « v » à gauche pour réordonner les lignes. Les connecteurs se gèrent dans leur onglet.
• Dans l'onglet Options générales, activez la demande de type à la création d'une liaison ; choisissez un type ou « Aucun » dans la fenêtre proposée.
• Aide > Légende affiche les types de connexion et leur couleur. Sa case à
  cocher limite la liste aux types de liens visibles et son état est mémorisé.
• Réglez dans Options générales l'écart minimal entre ports lors de leur déplacement et l'écart minimal entre liens ; les valeurs sont enregistrées dans param.json. Pendant le déplacement d'un port, ses voisins restent immobiles ; au relâchement, les ports à moins de 10 px s'écartent, puis l'écartement se propage aux ports à moins de 15 px. Pour ces deux seuils, l'écart configuré s'applique s'il est supérieur.
• Une liaison créée sans type est noire et continue par défaut.
• Choisissez le filtre dans la liste déroulante sous les menus ; « Suppr Filtre » réinitialise le choix. Le curseur règle l'opacité des autres liaisons ; Ctrl+F ouvre aussi la fenêtre Filtre.

GÉRER LES ENTRÉES, SORTIES ET LIAISONS
• Faites un clic droit sur un objet standard pour ajouter une entrée ou une sortie. Le sous-menu Éditer les ports permet de les renommer ou de les supprimer. Le clic droit sur une source la bascule ON/OFF.
• Sélectionnez un objet puis utilisez Shift+E pour lui ajouter une entrée ou Shift+S pour lui ajouter une sortie. Sélectionnez une source pour ajouter une sortie avec Shift+S.
• Shift+C active le mode connexion ; cliquez sur un port de sortie puis sur un port d'entrée.
• Les symboles des ports connectés reprennent la couleur de leur liaison.
• Supprimer un port connecté supprime aussi ses liaisons, après confirmation.

LISTE, SAUVEGARDE ET EXPORT
• Menu Fichier > Nouveau schéma (Ctrl+N) repart d'un schéma initial ; une confirmation de sauvegarde apparaît si le projet a été modifié.
• Menu Liste d'objets pour afficher la liste des objets ou celle des liaisons ; double-cliquez sur un élément pour ouvrir ses paramètres.
• Les types de connexion, les connecteurs, les options générales et les écarts entre ports et liens sont enregistrés dans param.json ; l'affectation d'un type à une liaison est conservée dans le schéma.
• Menu Fichier > Enregistrer (Ctrl+S) et Charger (Ctrl+O) pour sauvegarder ou restaurer un schéma dans le dossier projects. Charger affiche les fichiers JSON de ce dossier et de ses sous-dossiers ; l'option est désactivée si aucun fichier n'est disponible. Le chargement demande si vous souhaitez enregistrer le schéma actuel modifié.
• Menu Fichier > Exporter le schéma en PNG (Ctrl+Shift+S) pour enregistrer une image dans le dossier extracts.
• Menu Fichier > Quitter (Ctrl+Q) pour fermer l'application en proposant d'enregistrer les modifications, ou Ctrl+Shift+Q pour quitter sans enregistrer.""")
		manual.config(state="disabled")

	def show_legend(self):
		window = tk.Toplevel(self.root)
		window.title("Légende")
		window.geometry("360x140")
		window.transient(self.root)

		only_displayed_var = tk.BooleanVar(
			window, value=self.legend_only_displayed)
		footer = ttk.Frame(window, padding=(10, 0, 10, 10))
		footer.pack(side="bottom", fill="x")
		ttk.Checkbutton(
			footer, text="Limiter aux types de liens affichés",
			variable=only_displayed_var,
			command=lambda: update_legend_filter()
		).pack(anchor="w")

		container = ttk.Frame(window, padding=10)
		container.pack(fill="both", expand=True)
		canvas = tk.Canvas(container, highlightthickness=0)
		scrollbar = ttk.Scrollbar(
			container, orient="vertical", command=canvas.yview)
		canvas.configure(yscrollcommand=scrollbar.set)
		scrollbar.pack(side="right", fill="y")
		canvas.pack(side="left", fill="both", expand=True)
		rows = ttk.Frame(canvas)
		rows_window = canvas.create_window(
			(0, 0), window=rows, anchor="nw")
		rows.bind(
			"<Configure>",
			lambda _event: canvas.configure(
				scrollregion=canvas.bbox("all")))
		canvas.bind(
			"<Configure>",
			lambda event: canvas.itemconfigure(
				rows_window, width=event.width))

		def render_entries():
			for child in rows.winfo_children():
				child.destroy()
			legend_types = self.legend_connection_types(
				only_displayed_var.get())
			header = ttk.Frame(rows)
			header.pack(fill="x", pady=(0, 6))
			ttk.Label(header, width=5).pack(side="left")
			ttk.Label(
				header, text="Type de connexion", anchor="w"
			).pack(side="left", fill="x", expand=True)

			if not legend_types:
				ttk.Label(
					rows, text="Aucun lien à afficher dans la légende."
				).pack(fill="x", pady=6)
			for connection_type in legend_types:
				row = ttk.Frame(rows)
				row.pack(fill="x", pady=2)
				color = connection_type["color"] or "#000000"
				tk.Label(
					row, text="    ", width=4, relief="solid",
					background=color).pack(side="left", padx=(0, 8))
				ttk.Label(
					row, text=connection_type["name"], anchor="w"
				).pack(side="left", fill="x", expand=True)
			window.update_idletasks()
			height = min(560, max(140, 82 + 28 * max(1, len(legend_types))))
			window.geometry(f"360x{height}")

		def update_legend_filter():
			settings = {
				"connectors": self.connectors,
				"connection_types": self.connection_types,
				"ask_connection_type": self.ask_connection_type,
				"port_spacing": self.port_spacing,
				"link_spacing": self.link_spacing,
				"legend_only_displayed": only_displayed_var.get()}
			if self.save_app_settings(settings, window):
				self.legend_only_displayed = settings[
					"legend_only_displayed"]
				render_entries()
			else:
				only_displayed_var.set(self.legend_only_displayed)

		render_entries()

	def legend_connection_types(self, only_displayed):
		if not only_displayed:
			return list(self.connection_types)
		displayed_type_names = {
			edge.get("connection_type", "")
			for edge in self.edges
			if edge.get("connection_type")}
		return [
			connection_type for connection_type in self.connection_types
			if connection_type["name"] in displayed_type_names]

	def show_object_list(self):
		if self.object_list_window is not None:
			self.object_list_window.deiconify()
			self.object_list_window.lift()
			self.refresh_object_list()
			return
		window = tk.Toplevel(self.root)
		window.title("Objets affichés")
		window.geometry("360x400")
		window.transient(self.root)
		self.object_list_window = window

		list_frame = tk.Frame(window, padx=10, pady=10)
		list_frame.pack(fill="both", expand=True)
		tk.Label(
			list_frame, text="Double-cliquez sur un objet pour ouvrir ses paramètres."
		).pack(fill="x", pady=(0, 8))
		scrollbar = tk.Scrollbar(list_frame)
		scrollbar.pack(side="right", fill="y")
		listbox = tk.Listbox(list_frame, yscrollcommand=scrollbar.set,
							 exportselection=False)
		listbox.pack(side="left", fill="both", expand=True)
		scrollbar.config(command=listbox.yview)
		listbox.bind("<Double-Button-1>", self.open_list_object_properties)
		self.object_listbox = listbox

		buttons = tk.Frame(window, padx=10)
		buttons.pack(fill="x", pady=(0, 10))
		tk.Button(buttons, text="Supprimer", command=self.delete_list_object).pack(
			side="left")
		tk.Button(buttons, text="Fermer", command=self.close_object_list).pack(
			side="right")
		window.protocol("WM_DELETE_WINDOW", self.close_object_list)
		self.refresh_object_list()
		window.after_idle(self.refresh_object_list)

	def close_object_list(self):
		if self.object_list_window is not None:
			self.object_list_window.destroy()
		self.object_list_window = None
		self.object_listbox = None
		self.object_list_ids = []

	def refresh_object_list(self):
		if self.object_listbox is None:
			return
		selected_id = None
		selection = self.object_listbox.curselection()
		if selection and selection[0] < len(self.object_list_ids):
			selected_id = self.object_list_ids[selection[0]]
		self.object_list_ids = sorted(self.nodes)
		self.object_listbox.delete(0, tk.END)
		for node_id in self.object_list_ids:
			self.object_listbox.insert(
				tk.END, f"{self.nodes[node_id]['name']} (ID {node_id})")
		if selected_id in self.object_list_ids:
			index = self.object_list_ids.index(selected_id)
			self.object_listbox.selection_set(index)
			self.object_listbox.see(index)

	def open_list_object_properties(self, event):
		selection = self.object_listbox.curselection()
		if not selection or selection[0] >= len(self.object_list_ids):
			return
		node_id = self.object_list_ids[selection[0]]
		if node_id in self.nodes:
			self.edit_properties("node", node_id, (event.x_root, event.y_root))
		return "break"

	def delete_list_object(self):
		selection = self.object_listbox.curselection()
		if not selection or selection[0] >= len(self.object_list_ids):
			return
		self.remove_node(self.object_list_ids[selection[0]])

	def show_edge_list(self):
		if self.edge_list_window is not None:
			self.edge_list_window.deiconify()
			self.edge_list_window.lift()
			self.refresh_edge_list()
			return
		window = tk.Toplevel(self.root)
		window.title("Liaisons affichées")
		window.geometry("520x400")
		window.transient(self.root)
		self.edge_list_window = window

		list_frame = tk.Frame(window, padx=10, pady=10)
		list_frame.pack(fill="both", expand=True)
		tk.Label(
			list_frame,
			text="Double-cliquez sur une liaison pour modifier ses propriétés."
		).pack(fill="x", pady=(0, 8))
		scrollbar = tk.Scrollbar(list_frame)
		scrollbar.pack(side="right", fill="y")
		listbox = tk.Listbox(
			list_frame, yscrollcommand=scrollbar.set, exportselection=False)
		listbox.pack(side="left", fill="both", expand=True)
		scrollbar.config(command=listbox.yview)
		listbox.bind("<Double-Button-1>", self.open_list_edge_properties)
		self.edge_listbox = listbox

		buttons = tk.Frame(window, padx=10)
		buttons.pack(fill="x", pady=(0, 10))
		tk.Button(
			buttons, text="Modifier...", command=self.open_list_edge_properties
		).pack(side="left")
		tk.Button(
			buttons, text="Supprimer", command=self.delete_list_edge
		).pack(side="left", padx=6)
		tk.Button(buttons, text="Fermer", command=self.close_edge_list).pack(
			side="right")
		window.protocol("WM_DELETE_WINDOW", self.close_edge_list)
		self.refresh_edge_list()
		window.after_idle(self.refresh_edge_list)

	def close_edge_list(self):
		if self.edge_list_window is not None:
			self.edge_list_window.destroy()
		self.edge_list_window = None
		self.edge_listbox = None
		self.edge_list_ids = []

	def edge_description(self, index, edge):
		def endpoint_description(endpoint, direction):
			node_id = endpoint["node"]
			port_id = endpoint["port"]
			node = self.nodes[node_id]
			port = next(
				port for port in node[direction + "s"] if port["id"] == port_id)
			return f"{node['name']} / {port['name']}"

		source = endpoint_description(edge["source"], "output")
		target = endpoint_description(edge["target"], "input")
		return f"Liaison {index + 1} : {source} -> {target}"

	def refresh_edge_list(self):
		if self.edge_listbox is None:
			return
		selected_edge = None
		selection = self.edge_listbox.curselection()
		if selection and selection[0] < len(self.edge_list_ids):
			selected_index = self.edge_list_ids[selection[0]]
			if selected_index < len(self.edges):
				selected_edge = self.edges[selected_index]
		self.edge_list_ids = list(range(len(self.edges)))
		self.edge_listbox.delete(0, tk.END)
		for index, edge in enumerate(self.edges):
			self.edge_listbox.insert(tk.END, self.edge_description(index, edge))
		if selected_edge is not None:
			selected_index = next(
				(index for index, edge in enumerate(self.edges)
				 if edge is selected_edge), None)
			if selected_index is not None:
				self.edge_listbox.selection_set(selected_index)
				self.edge_listbox.see(selected_index)

	def open_list_edge_properties(self, event=None):
		selection = self.edge_listbox.curselection()
		if not selection or selection[0] >= len(self.edge_list_ids):
			return
		edge_index = self.edge_list_ids[selection[0]]
		if edge_index < len(self.edges):
			position = ((event.x_root, event.y_root) if event is not None else None)
			self.edit_properties("edge", edge_index, position)
		return "break"

	def delete_list_edge(self):
		selection = self.edge_listbox.curselection()
		if not selection or selection[0] >= len(self.edge_list_ids):
			return
		edge_index = self.edge_list_ids[selection[0]]
		if edge_index >= len(self.edges):
			self.refresh_edge_list()
			return
		del self.edges[edge_index]
		self.is_dirty = True
		self.draw_edges()

	def delete_selected_node(self, event):
		focused_widget = self.root.focus_get()
		if focused_widget is not None and focused_widget.winfo_class() in (
				"Entry", "TEntry", "Spinbox", "TSpinbox", "TCombobox", "Text",
				"Listbox"):
			return "break"
		node_id = self.selected_node
		if node_id is None:
			return "break"
		self.remove_node(node_id)
		return "break"

	def remove_node(self, node_id):
		if node_id not in self.nodes:
			return False
		self.canvas.delete(f"node:{node_id}")
		del self.nodes[node_id]
		self.is_dirty = True
		self.edges = [
			edge for edge in self.edges
			if edge["source"]["node"] != node_id and edge["target"]["node"] != node_id]
		if self.selected_node == node_id:
			self.selected_node = None
			self.resizing_node = None
			self.resize_corner = None
			self.resize_anchor = None
		if self.drag_node == node_id:
			self.drag_node = None
			self.last_pos = None
		if self.connection_start and self.connection_start["node"] == node_id:
			self.connecting = False
			self.connection_start = None
			self.canvas.config(cursor="")
			self.status_label.config(text="")
		self.draw_edges()
		self.refresh_object_list()
		return True

	def show_context_menu(self, event):
		item = self.canvas.find_withtag("current")
		if not item:
			return
		canvas_item = item[0]
		node_id = self.node_from_item(canvas_item)
		edge_index = None
		for tag in self.canvas.gettags(canvas_item):
			if tag.startswith("edge:"):
				edge_index = int(tag.split(":")[1])
				break

		if node_id is None and (edge_index is None or edge_index >= len(self.edges)):
			return
		if node_id is None:
			return
		port = self.port_from_item(canvas_item)
		if (port is not None
				and self.cycle_logical_case(
					port["node"], port["direction"], port["id"])):
			return "break"
		if self.nodes[node_id].get("kind") == "source":
			self.toggle_source(node_id)
			return "break"
		context_menu = tk.Menu(self.root, tearoff=0)
		locked = self.nodes[node_id].get("locked", False)
		context_menu.add_command(
			label=("Rendre déplaçable" if locked else "Rendre indéplaçable"),
			command=lambda: self.toggle_node_lock(node_id))
		context_menu.add_separator()
		context_menu.add_command(
			label="Ajouter une entrée...",
			command=lambda: self.add_port(node_id, "input"))
		context_menu.add_command(
			label="Ajouter une sortie...",
			command=lambda: self.add_port(node_id, "output"))
		context_menu.add_separator()
		ports_menu = tk.Menu(context_menu, tearoff=0)
		for direction, label, ports_key in (
			("input", "Entrées", "inputs"), ("output", "Sorties", "outputs")):
			direction_menu = tk.Menu(ports_menu, tearoff=0)
			ports = self.nodes[node_id][ports_key]
			if ports:
				for port in ports:
					port_menu = tk.Menu(direction_menu, tearoff=0)
					port_menu.add_command(
						label="Renommer...",
						command=lambda p=port, d=direction:
							self.edit_port_name(node_id, d, p["id"]))
					port_menu.add_command(
						label="Supprimer",
						command=lambda p=port, d=direction:
							self.delete_port(node_id, d, p["id"]))
					direction_menu.add_cascade(label=port["name"], menu=port_menu)
			else:
				direction_menu.add_command(
					label="Aucun port", state="disabled")
			ports_menu.add_cascade(label=label, menu=direction_menu)
		context_menu.add_cascade(label="Éditer les ports", menu=ports_menu)
		context_menu.tk_popup(event.x_root, event.y_root)

	def cycle_logical_case(self, node_id, direction, port_id):
		node = self.nodes[node_id]
		if (not node.get("distribution_matrix", False)
				or not node.get("logical_display", False)):
			return False
		for function in node.get("logical_functions", []):
			if (function["source_direction"] != direction
					or function["source_port"] != port_id):
				continue
			cases = self.logical_function_cases(function)
			if len(cases) < 2:
				return False
			function["active_case"] = (
				(function.get("active_case", 0) + 1) % len(cases))
			self.is_dirty = True
			self.redraw_node(node_id)
			return True
		return False

	def edit_port_name(self, node_id, direction, port_id):
		ports = self.nodes[node_id][direction + "s"]
		port = next(port for port in ports if port["id"] == port_id)
		label = "l'entrée" if direction == "input" else "la sortie"
		name = simpledialog.askstring(
			"Renommer un port", f"Nom de {label} :",
			initialvalue=port["name"], parent=self.root)
		if name and name.strip():
			name = name.strip()
			if name != port["name"]:
				port["name"] = name
				self.is_dirty = True
				self.redraw_node(node_id)

	def delete_port(self, node_id, direction, port_id):
		port_label = "entrée" if direction == "input" else "sortie"
		endpoint_key = "target" if direction == "input" else "source"
		endpoint = {"node": node_id, "port": port_id}
		connected_edges = [
			edge for edge in self.edges
			if edge[endpoint_key] == endpoint]
		message = f"Supprimer cette {port_label} ?"
		if connected_edges:
			message = (f"Supprimer cette {port_label} supprimera également "
					   f"{len(connected_edges)} liaison(s). Continuer ?")
		if not messagebox.askyesno("Supprimer un port", message, parent=self.root):
			return
		ports_key = direction + "s"
		self.nodes[node_id][ports_key] = [
			port for port in self.nodes[node_id][ports_key] if port["id"] != port_id]
		if connected_edges:
			self.edges = [edge for edge in self.edges if edge[endpoint_key] != endpoint]
		self.prune_logical_functions(self.nodes[node_id])
		self.is_dirty = True
		self.redraw_node(node_id)

	def edit_source_properties(self, node_id, position=None):
		node = self.nodes[node_id]
		dialog = tk.Toplevel(self.root)
		dialog.title("Paramètres de la source")
		dialog.geometry("460x180")
		dialog.transient(self.root)
		dialog.resizable(False, False)
		content = ttk.Frame(dialog, padding=12)
		content.pack(fill="both", expand=True)
		content.grid_columnconfigure(1, weight=1)

		name_var = tk.StringVar(dialog, value=node["name"])
		ttk.Label(content, text="Nom :").grid(
			row=0, column=0, sticky="w", padx=(0, 10), pady=6)
		name_entry = ttk.Entry(content, textvariable=name_var)
		name_entry.grid(row=0, column=1, sticky="ew", pady=6)

		type_names = [item["name"] for item in self.connection_types]
		current_type = node.get("source_connection_type", "")
		type_var = tk.StringVar(
			dialog, value=current_type if current_type in type_names else "")
		ttk.Label(content, text="Type de données envoyé :").grid(
			row=1, column=0, sticky="w", padx=(0, 10), pady=6)
		type_choice = ttk.Combobox(
			content, textvariable=type_var, values=[""] + type_names,
			state="readonly")
		type_choice.grid(row=1, column=1, sticky="ew", pady=6)

		def apply_properties():
			name = name_var.get().strip()
			if not name:
				messagebox.showerror(
					"Nom invalide", "Le nom de la source ne peut pas être vide.",
					parent=dialog)
				return
			connection_type_name = type_var.get()
			if connection_type_name and connection_type_name not in type_names:
				messagebox.showerror(
					"Type de données invalide",
					"Choisissez un type de connexion dans la liste.",
					parent=dialog)
				return
			if connection_type_name != current_type:
				for edge in self.edges:
					if edge["source"]["node"] == node_id:
						self.apply_connection_type_to_edge(
							edge, connection_type_name)
			node["name"] = name
			node["source_connection_type"] = connection_type_name
			self.redraw_node(node_id)
			self.refresh_object_list()
			self.refresh_edge_list()
			self.is_dirty = True
			dialog.destroy()

		buttons = ttk.Frame(content)
		buttons.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(12, 0))
		ttk.Button(
			buttons, text="Annuler", command=dialog.destroy
		).pack(side="right")
		ttk.Button(
			buttons, text="Appliquer", command=apply_properties
		).pack(side="right", padx=(0, 8))
		dialog.bind("<Return>", lambda _event: apply_properties())
		dialog.bind("<Escape>", lambda _event: dialog.destroy())
		dialog.protocol("WM_DELETE_WINDOW", dialog.destroy)
		if position is not None:
			self.position_window_at_pointer(dialog, *position)
		dialog.grab_set()
		name_entry.focus_set()

	def edit_properties(self, item_type, item_id, position=None):
		if item_type == "edge":
			self.edit_connection_type_for_edge(item_id)
			return
		item = self.nodes[item_id]
		if item.get("kind") == "source":
			self.edit_source_properties(item_id, position)
			return
		dialog = tk.Toplevel(self.root)
		dialog.title("Propriétés de l'objet")
		dialog.geometry("760x500")
		dialog.transient(self.root)
		dialog.resizable(False, False)

		notebook = ttk.Notebook(dialog)
		notebook.pack(fill="both", expand=True, padx=10, pady=10)
		io_tab = ttk.Frame(notebook, padding=10)
		behavior_tab = ttk.Frame(notebook, padding=10)
		general_tab = ttk.Frame(notebook, padding=10)
		logic_tab = ttk.Frame(notebook, padding=10)
		notebook.add(io_tab, text="I/O")
		notebook.add(behavior_tab, text="Comportement")
		notebook.add(general_tab, text="Paramètres généraux")
		logic_listbox = tk.Listbox(logic_tab, height=12, exportselection=False)
		logic_listbox.pack(fill="both", expand=True, padx=4, pady=4)
		ttk.Button(
			logic_tab, text="Nouveau",
			command=lambda: open_new_logical_function()
		).pack(anchor="e", padx=4, pady=(4, 0))

		io_container = ttk.Frame(io_tab)
		io_container.pack(fill="both", expand=True)
		io_canvas = tk.Canvas(io_container, highlightthickness=0)
		io_scrollbar = ttk.Scrollbar(
			io_container, orient="vertical", command=io_canvas.yview)
		io_canvas.configure(yscrollcommand=io_scrollbar.set)
		io_scrollbar.pack(side="right", fill="y")
		io_canvas.pack(side="left", fill="both", expand=True)
		io_table = ttk.Frame(io_canvas)
		io_canvas_window = io_canvas.create_window(
			(0, 0), window=io_table, anchor="nw")
		io_table.bind(
			"<Configure>",
			lambda _event: io_canvas.configure(
				scrollregion=io_canvas.bbox("all")))
		io_canvas.bind(
			"<Configure>",
			lambda event: io_canvas.itemconfigure(
				io_canvas_window, width=event.width))
		for column, (heading, weight, minimum) in enumerate((
				("Port", 1, 100), ("Nom", 3, 180),
				("Type de connecteur", 2, 170), ("", 0, 32))):
			io_table.grid_columnconfigure(
				column, weight=weight, minsize=minimum)
			ttk.Label(io_table, text=heading, anchor="w").grid(
				row=0, column=column, sticky="ew", padx=4, pady=(0, 6))

		port_rows = []
		deleted_ports = []
		empty_ports_message = [None]

		def update_empty_ports_message():
			if port_rows:
				if empty_ports_message[0] is not None:
					empty_ports_message[0].destroy()
					empty_ports_message[0] = None
			elif empty_ports_message[0] is None:
				empty_ports_message[0] = ttk.Label(
					io_table, text="Aucune entrée ni sortie.")
				empty_ports_message[0].grid(
					row=1, column=0, columnspan=4, sticky="w", padx=4, pady=6)

		def remove_io_port(port_row):
			direction, port, _name_var, _connector_var, _label, widgets = port_row
			port_label = "entrée" if direction == "input" else "sortie"
			endpoint_key = "target" if direction == "input" else "source"
			endpoint = {"node": item_id, "port": port["id"]}
			connected_edges = [
				edge for edge in self.edges
				if edge[endpoint_key] == endpoint]
			message = f"Supprimer cette {port_label} ?"
			if connected_edges:
				message = (
					f"Supprimer cette {port_label} supprimera également "
					f"{len(connected_edges)} liaison(s). Continuer ?")
			if not messagebox.askyesno(
					"Supprimer un port", message, parent=dialog):
				return
			deleted_ports.append((direction, port["id"]))
			port_rows.remove(port_row)
			for widget in widgets:
				widget.destroy()
			for direction_key, prefix in (("input", "Entrée"), ("output", "Sortie")):
				for index, row_data in enumerate(
						(row for row in port_rows if row[0] == direction_key), start=1):
					row_data[4].configure(text=f"{prefix} {index}")
			update_empty_ports_message()
			render_logical_functions()

		row = 1
		for direction, ports in (
				("input", item["inputs"]), ("output", item["outputs"])):
			label = "Entrée" if direction == "input" else "Sortie"
			for index, original_port in enumerate(ports, start=1):
				port = dict(original_port)
				port.setdefault("connector", "")
				port_label = f"{label} {index}"
				port_label_widget = ttk.Label(
					io_table, text=port_label, anchor="w")
				port_label_widget.grid(
					row=row, column=0, sticky="ew", padx=4, pady=3)
				name_var = tk.StringVar(value=port["name"])
				name_entry = ttk.Entry(io_table, textvariable=name_var)
				name_entry.grid(
					row=row, column=1, sticky="ew", padx=4, pady=3)
				connector_choices = [""] + list(self.connectors)
				if port["connector"] and port["connector"] not in connector_choices:
					connector_choices.append(port["connector"])
				connector_var = tk.StringVar(value=port["connector"])
				connector_choice = ttk.Combobox(
					io_table, textvariable=connector_var,
					values=connector_choices, state="readonly")
				connector_choice.grid(
					row=row, column=2, sticky="ew", padx=4, pady=3)
				row_widgets = [
					port_label_widget, name_entry, connector_choice]
				port_row = (
					direction, port, name_var, connector_var,
					port_label_widget, row_widgets)
				delete_button = ttk.Button(
					io_table, text="X", width=3,
					command=lambda row_data=port_row:
						remove_io_port(row_data))
				delete_button.grid(
					row=row, column=3, sticky="ew", padx=4, pady=3)
				row_widgets.append(delete_button)
				port_rows.append(port_row)
				row += 1
		update_empty_ports_message()

		working_logical_functions = [
			{
				"source_direction": function["source_direction"],
				"source_port": function["source_port"],
				"opposites": [
					dict(opposite) for opposite in function["opposites"]]}
			for function in item.get("logical_functions", [])]

		def current_logic_ports():
			ports = []
			direction_indices = {"input": 0, "output": 0}
			for (direction, port, name_var, _connector_var,
					_label_widget, _row_widgets) in port_rows:
				direction_indices[direction] += 1
				prefix = "Entrée" if direction == "input" else "Sortie"
				ports.append({
					"direction": direction, "id": port["id"],
					"name": name_var.get().strip(),
					"label": (
						f"{prefix} {direction_indices[direction]} : "
						f"{name_var.get().strip()} (port {port['id']})")})
			return ports

		displayed_function_indices = []

		def render_logical_functions():
			logic_listbox.delete(0, tk.END)
			displayed_function_indices.clear()
			ports_by_direction = {
				direction: {
					port["id"]: port
					for port in current_logic_ports()
					if port["direction"] == direction}
				for direction in ("input", "output")}
			for index, function in enumerate(working_logical_functions):
				direction = function["source_direction"]
				source = ports_by_direction[direction].get(
					function["source_port"])
				opposite_direction = (
					"output" if direction == "input" else "input")
				opposite_ports = ports_by_direction[opposite_direction]
				if source is None or any(
						opposite["port"] not in opposite_ports
						for opposite in function["opposites"]):
					continue
				formula = []
				for opposite in function["opposites"]:
					formula.extend((
						opposite_ports[opposite["port"]]["label"],
						opposite["operator"]))
				logic_listbox.insert(
					tk.END, f"{source['label']} → {' '.join(formula).rstrip()}")
				displayed_function_indices.append(index)

		def open_new_logical_function(function_index=None):
			ports = current_logic_ports()
			function_to_edit = (
				working_logical_functions[function_index]
				if function_index is not None
				and 0 <= function_index < len(working_logical_functions)
				else None)
			if function_index is not None and function_to_edit is None:
				return
			other_functions = [
				function for index, function
				in enumerate(working_logical_functions)
				if index != function_index]
			used_ports = self.associated_logical_ports(
				other_functions)
			available_ports = [
				port for port in ports
				if (port["direction"], port["id"]) not in used_ports]
			source_choices = [
				port for port in available_ports
				if sum(
					other["direction"] != port["direction"]
					for other in available_ports) >= 2]
			if not source_choices:
				messagebox.showinfo(
					"Fonction logique",
					"Il faut au moins deux ports opposés au port de départ pour créer une fonction logique.",
					parent=dialog)
				return

			function_dialog = tk.Toplevel(dialog)
			function_dialog.title(
				"Modifier la fonction logique" if function_to_edit
				else "Nouvelle fonction logique")
			function_dialog.geometry("680x440")
			function_dialog.transient(dialog)
			function_dialog.grab_set()
			source_frame = ttk.Frame(function_dialog, padding=(10, 10, 10, 6))
			source_frame.pack(fill="x")
			ttk.Label(source_frame, text="Port de l'objet :").pack(side="left")
			source_var = tk.StringVar(function_dialog)
			source_by_label = {
				port["label"]: port for port in source_choices}
			source_choice = ttk.Combobox(
				source_frame, textvariable=source_var,
				values=list(source_by_label), state="readonly")
			source_choice.pack(side="left", fill="x", expand=True, padx=(8, 0))

			pair_container = ttk.Frame(function_dialog)
			pair_container.pack(fill="both", expand=True, padx=10, pady=4)
			pair_canvas = tk.Canvas(pair_container, highlightthickness=0)
			pair_scrollbar = ttk.Scrollbar(
				pair_container, orient="vertical", command=pair_canvas.yview)
			pair_canvas.configure(yscrollcommand=pair_scrollbar.set)
			pair_scrollbar.pack(side="right", fill="y")
			pair_canvas.pack(side="left", fill="both", expand=True)
			pair_rows_frame = ttk.Frame(pair_canvas)
			pair_window = pair_canvas.create_window(
				(0, 0), window=pair_rows_frame, anchor="nw")
			pair_rows_frame.bind(
				"<Configure>",
				lambda _event: pair_canvas.configure(
					scrollregion=pair_canvas.bbox("all")))
			pair_canvas.bind(
				"<Configure>",
				lambda event: pair_canvas.itemconfigure(
					pair_window, width=event.width))
			for column, (heading, weight) in enumerate((
					("", 0), ("Ports opposés", 1), ("Opérateur logique", 0))):
				pair_rows_frame.grid_columnconfigure(column, weight=weight)
				ttk.Label(pair_rows_frame, text=heading).grid(
					row=0, column=column, sticky="w", padx=4, pady=(0, 6))

			pairs = []
			opposite_choices = []
			max_pairs = [0]
			save_button = None

			def update_target_choices():
				used_ports = {
					target_by_label.get(pair["target_var"].get(), {}).get("id")
					for pair in pairs}
				for pair in pairs:
					current_label = pair["target_var"].get()
					allowed = [
						"", *[
							port["label"] for port in opposite_choices
							if (port["id"] not in used_ports
								or port["label"] == current_label)]]
					pair["target_choice"].configure(values=allowed)
					if current_label not in allowed:
						pair["target_var"].set("")
				update_save_state()

			def update_operator_choices():
				for index, pair in enumerate(pairs):
					choices = (
						("",) if index == len(pairs) - 1
						and len(pairs) >= max_pairs[0]
						else ("", "&", "|"))
					pair["operator_choice"].configure(values=choices)
					if pair["operator_var"].get() not in choices:
						pair["operator_var"].set("")

			def remove_pairs_after(index):
				for pair in pairs[index + 1:]:
					pair["row"].destroy()
				del pairs[index + 1:]
				update_operator_choices()
				update_target_choices()

			def add_pair(initial_target="", initial_operator=""):
				index = len(pairs)
				row = ttk.Frame(pair_rows_frame)
				row.grid(
					row=index + 1, column=0, columnspan=3,
					sticky="ew", padx=4, pady=3)
				ttk.Label(
					row, text="→" if index == 0 else ""
				).grid(row=0, column=0, sticky="w", padx=(0, 8))
				target_var = tk.StringVar(
					function_dialog, value=initial_target)
				target_choice = ttk.Combobox(
					row, textvariable=target_var,
					values=[""] + [port["label"] for port in opposite_choices],
					state="readonly")
				target_choice.grid(row=0, column=1, sticky="ew", padx=(0, 8))
				operator_var = tk.StringVar(
					function_dialog, value=initial_operator)
				operator_choice = ttk.Combobox(
					row, textvariable=operator_var,
					values=("", "&", "|"), state="readonly", width=8)
				operator_choice.grid(row=0, column=2, sticky="ew")
				row.grid_columnconfigure(1, weight=1)
				pair = {
					"row": row, "target_var": target_var,
					"target_choice": target_choice,
					"operator_var": operator_var,
					"operator_choice": operator_choice}
				pairs.append(pair)
				target_choice.bind(
					"<<ComboboxSelected>>",
					lambda _event: update_target_choices())

				def operator_selected(_event, pair_index=index):
					operator = pairs[pair_index]["operator_var"].get()
					if not operator:
						remove_pairs_after(pair_index)
					elif (pair_index == len(pairs) - 1
						  and len(pairs) < max_pairs[0]):
						add_pair()
					update_operator_choices()
					update_target_choices()

				operator_choice.bind(
					"<<ComboboxSelected>>", operator_selected)
				update_operator_choices()
				update_target_choices()
				if index:
					pair_canvas.after_idle(
						lambda: pair_canvas.yview_moveto(1))

			def update_save_state():
				if save_button is None:
					return
				valid_targets = [
					target_by_label.get(pair["target_var"].get())
					for pair in pairs]
				valid = (
					source_var.get() in source_by_label
					and len(pairs) >= 2
					and all(valid_targets)
					and len({
						port["id"] for port in valid_targets if port
					}) == len(pairs)
					and all(
						pair["operator_var"].get() in ("&", "|")
						for pair in pairs[:-1])
					and pairs[-1]["operator_var"].get() == "")
				save_button.configure(state="normal" if valid else "disabled")

			target_by_label = {}

			def update_source(_event=None, use_existing=False):
				for pair in pairs:
					pair["row"].destroy()
				pairs.clear()
				selected_source = source_by_label.get(source_var.get())
				opposite_choices[:] = [
					port for port in available_ports
					if selected_source is not None
					and port["direction"] != selected_source["direction"]]
				target_by_label.clear()
				target_by_label.update({
					port["label"]: port for port in opposite_choices})
				max_pairs[0] = len(opposite_choices)
				initial_opposites = (
					function_to_edit["opposites"]
					if (use_existing and function_to_edit is not None
						and selected_source is not None
						and selected_source["direction"]
						== function_to_edit["source_direction"]
						and selected_source["id"]
						== function_to_edit["source_port"])
					else [])
				for opposite in initial_opposites:
					port = next(
						(port for port in opposite_choices
						 if port["id"] == opposite["port"]), None)
					if port is not None:
						add_pair(port["label"], opposite["operator"])
				if not initial_opposites:
					add_pair()

			initial_source = (
				{
					"direction": function_to_edit["source_direction"],
					"id": function_to_edit["source_port"]}
				if function_to_edit is not None else None)
			initial_source_label = next(
				(port["label"] for port in source_choices
				 if initial_source is not None
				 and port["direction"] == initial_source["direction"]
				 and port["id"] == initial_source["id"]),
				next(iter(source_by_label)))
			source_choice.set(initial_source_label)
			source_choice.bind("<<ComboboxSelected>>", update_source)
			update_source(use_existing=True)

			buttons = ttk.Frame(function_dialog, padding=(10, 4, 10, 10))
			buttons.pack(fill="x")
			ttk.Button(
				buttons, text="Annuler",
				command=function_dialog.destroy
			).pack(side="right")
			save_button = ttk.Button(
				buttons, text="Appliquer" if function_to_edit else "Ajouter",
				command=lambda: save_logical_function())
			save_button.pack(side="right", padx=(0, 8))
			update_save_state()

			def save_logical_function():
				source = source_by_label[source_var.get()]
				updated_function = {
					"source_direction": source["direction"],
					"source_port": source["id"],
					"opposites": [
						{
							"port": target_by_label[pair["target_var"].get()]["id"],
							"operator": pair["operator_var"].get()}
						for pair in pairs],
					"active_case": 0}
				if function_to_edit is None:
					working_logical_functions.append(updated_function)
				else:
					case_count = len(
						self.logical_function_cases(updated_function))
					updated_function["active_case"] = min(
						function_to_edit.get("active_case", 0), case_count - 1)
					working_logical_functions[function_index] = updated_function
				render_logical_functions()
				function_dialog.destroy()

		def edit_selected_logical_function(_event=None):
			selection = logic_listbox.curselection()
			if selection and selection[0] < len(displayed_function_indices):
				open_new_logical_function(
					displayed_function_indices[selection[0]])
			return "break"

		logic_listbox.bind(
			"<Double-Button-1>", edit_selected_logical_function)

		for port_row in port_rows:
			port_row[2].trace_add(
				"write", lambda *_args: render_logical_functions())
		render_logical_functions()

		def add_color_row(row, label, initial_color):
			color_var = tk.StringVar(value=initial_color)
			tk.Label(general_tab, text=label).grid(
				row=row, column=0, padx=10, pady=6, sticky="w")
			swatch = tk.Label(
				general_tab, text="     ", width=5, background=initial_color,
				relief="sunken")
			swatch.grid(row=row, column=1, padx=5, pady=6)

			def choose_color():
				_, color = colorchooser.askcolor(
					color=color_var.get(), parent=dialog, title=f"Choisir {label.lower()}")
				if color:
					color_var.set(color)
					swatch.config(background=color)

			tk.Button(general_tab, text="Choisir...", command=choose_color).grid(
				row=row, column=2, padx=10, pady=6)
			return color_var

		name_var = tk.StringVar(value=item["name"])
		tk.Label(general_tab, text="Nom :").grid(
			row=0, column=0, padx=10, pady=8, sticky="w")
		tk.Entry(general_tab, textvariable=name_var).grid(
			row=0, column=1, columnspan=2, padx=10, pady=8, sticky="ew")
		options = {
			"oval": "Ellipse", "rectangle": "Rectangle", "diamond": "Losange"}
		option_var = tk.StringVar(value=options[item["shape"]])
		tk.Label(general_tab, text="Forme :").grid(
			row=1, column=0, padx=10, pady=8, sticky="w")
		tk.OptionMenu(general_tab, option_var, *options.values()).grid(
			row=1, column=1, columnspan=2, padx=10, pady=8, sticky="ew")
		text_font_var = tk.StringVar(value=item["text_font"])
		font_families = sorted(set(tkfont.families(self.root)) | {item["text_font"]})
		tk.Label(general_tab, text="Police :").grid(
			row=2, column=0, padx=10, pady=6, sticky="w")
		ttk.Combobox(
			general_tab, textvariable=text_font_var, values=font_families,
			state="readonly", width=24).grid(
				row=2, column=1, columnspan=2, padx=10, pady=6, sticky="ew")
		text_size_var = tk.StringVar(value=str(item["text_size"]))
		tk.Label(general_tab, text="Taille du texte :").grid(
			row=3, column=0, padx=10, pady=6, sticky="w")
		tk.Spinbox(
			general_tab, from_=6, to=72, textvariable=text_size_var, width=6).grid(
				row=3, column=1, padx=10, pady=6, sticky="w")
		fill_var = add_color_row(4, "Couleur de fond :", item["color"])
		outline_var = add_color_row(
			5, "Couleur de bordure :", item["outline_color"])
		text_color_var = add_color_row(
			6, "Couleur du texte :", item["text_color"])
		distribution_matrix_var = tk.BooleanVar(
			dialog, value=item.get("distribution_matrix", False))
		locked_var = tk.BooleanVar(
			dialog, value=item.get("locked", False))
		logical_display_var = tk.BooleanVar(
			dialog, value=item.get("logical_display", False))

		def update_logic_tab_visibility():
			logic_tab_id = str(logic_tab)
			if distribution_matrix_var.get():
				logical_display_checkbox.grid()
				if logic_tab_id not in notebook.tabs():
					notebook.add(logic_tab, text="Comportement Logique")
			else:
				logical_display_var.set(False)
				logical_display_checkbox.grid_remove()
				if logic_tab_id in notebook.tabs():
					if notebook.select() == logic_tab_id:
						notebook.select(behavior_tab)
					notebook.forget(logic_tab)

		ttk.Checkbutton(
			behavior_tab, text="Matrice de distribution",
			variable=distribution_matrix_var,
			command=update_logic_tab_visibility
		).grid(row=0, column=0, padx=10, pady=8, sticky="w")
		logical_display_checkbox = ttk.Checkbutton(
			behavior_tab, text="Affichage logique",
			variable=logical_display_var
		)
		logical_display_checkbox.grid(
			row=1, column=0, padx=10, pady=8, sticky="w")
		ttk.Checkbutton(
			general_tab, text="Indéplaçable",
			variable=locked_var
		).grid(row=7, column=0, columnspan=3, padx=10, pady=8, sticky="w")
		update_logic_tab_visibility()

		def apply_properties():
			colors = [fill_var.get(), outline_var.get(), text_color_var.get()]
			if any(not re.fullmatch(r"#[0-9a-fA-F]{6}", color) for color in colors):
				messagebox.showerror("Couleur invalide", "Choisissez une couleur valide.",
									 parent=dialog)
				return
			name = name_var.get().strip()
			if not name:
				messagebox.showerror(
					"Nom invalide", "Le nom de l'objet ne peut pas être vide.",
					parent=dialog)
				return
			try:
				text_size = int(text_size_var.get())
			except ValueError:
				messagebox.showerror(
					"Taille invalide", "La taille du texte doit être un nombre entier.",
					parent=dialog)
				return
			if not 6 <= text_size <= 72:
				messagebox.showerror(
					"Taille invalide", "Choisissez une taille de texte entre 6 et 72.",
					parent=dialog)
				return
			option = next(
				key for key, label in options.items()
				if label == option_var.get())
			for (_direction, port, port_name_var, connector_var,
					port_label, _row_widgets) in port_rows:
				port_label = port_label.cget("text")
				port_name = port_name_var.get().strip()
				if not port_name:
					messagebox.showerror(
						"Nom de port invalide",
						f"Le nom de {port_label.lower()} ne peut pas être vide.",
						parent=dialog)
					return
				port["name"] = port_name
				port["connector"] = connector_var.get()
			for direction, port_id in deleted_ports:
				endpoint_key = "target" if direction == "input" else "source"
				endpoint = {"node": item_id, "port": port_id}
				self.edges = [
					edge for edge in self.edges
					if edge[endpoint_key] != endpoint]
			item["inputs"] = [
				port for direction, port, *_ in port_rows if direction == "input"]
			item["outputs"] = [
				port for direction, port, *_ in port_rows if direction == "output"]
			item["logical_functions"] = working_logical_functions
			self.prune_logical_functions(item)
			item["name"] = name
			item["outline_color"] = outline_var.get()
			item["text_color"] = text_color_var.get()
			item["text_size"] = text_size
			item["text_font"] = text_font_var.get()
			item["color"] = fill_var.get()
			item["shape"] = option
			item["distribution_matrix"] = distribution_matrix_var.get()
			item["locked"] = locked_var.get()
			item["logical_display"] = (
				logical_display_var.get() and distribution_matrix_var.get())
			self.redraw_node(item_id)
			self.refresh_object_list()
			self.is_dirty = True
			dialog.destroy()

		buttons = tk.Frame(dialog)
		buttons.pack(fill="x", padx=10, pady=(0, 10))
		tk.Button(buttons, text="Appliquer", command=apply_properties).pack(
			side="left", padx=5)
		tk.Button(buttons, text="Annuler", command=dialog.destroy).pack(
			side="left", padx=5)
		if position is not None:
			self.position_window_at_pointer(dialog, *position)
		dialog.grab_set()

	def edit_connection_type_for_edge(self, edge_index):
		if not 0 <= edge_index < len(self.edges):
			return
		edge = self.edges[edge_index]
		if (self.filter_data_type is not None
				and edge.get("data_type", "") != self.filter_data_type):
			return
		accepted, type_name = self.choose_connection_type_for_edge(
			current_type_name=edge.get("connection_type", ""),
			button_label="Appliquer")
		if not accepted:
			return
		if type_name is None:
			properties = {
				"connection_type": "", "color": "#000000",
				"style": "solid", "data_type": ""}
		else:
			connection_type = next(
				item for item in self.connection_types
				if item["name"] == type_name)
			properties = {
				"connection_type": type_name,
				"color": connection_type["color"] or "#000000",
				"style": connection_type["style"] or "solid",
				"data_type": connection_type["data_type"]}
		if any(edge.get(key) != value for key, value in properties.items()):
			edge.update(properties)
			self.is_dirty = True
			self.draw_edges()

	def position_window_at_pointer(self, window, x, y):
		window.update_idletasks()
		max_x = max(0, window.winfo_screenwidth() - window.winfo_reqwidth())
		max_y = max(0, window.winfo_screenheight() - window.winfo_reqheight())
		x = max(0, min(x, max_x))
		y = max(0, min(y, max_y))
		window.geometry(f"+{x}+{y}")

	def start_connection(self):
		self.connecting = True
		self.connection_start = None
		self.canvas.config(cursor="crosshair")
		self.status_label.config(text="Cliquez sur une sortie, puis sur une entrée.")

	def start_connection_shortcut(self, event):
		return self.run_shortcut(event, self.start_connection, shift_only=True)

	def cancel_connection(self, _event=None):
		if not self.connecting:
			return "break"
		self.connecting = False
		self.connection_start = None
		self.canvas.config(cursor="")
		self.status_label.config(text="Mode connexion annulé.")
		return "break"

	def choose_connection_type_for_edge(
			self, current_type_name=None, button_label="Créer la liaison"):
		dialog = tk.Toplevel(self.root)
		dialog.title("Type de connexion")
		dialog.transient(self.root)
		dialog.resizable(False, False)
		names = [connection_type["name"] for connection_type in self.connection_types]
		no_type_label = "Aucun"
		suffix = 2
		while no_type_label in names:
			no_type_label = f"Aucun ({suffix})"
			suffix += 1
		choices = names + [no_type_label]

		content = ttk.Frame(dialog, padding=12)
		content.pack(fill="both", expand=True)
		ttk.Label(content, text="Choisissez le type de cette connexion :").pack(
			anchor="w")
		type_choice = ttk.Combobox(
			content, values=choices, state="readonly", width=32)
		type_choice.current(
			names.index(current_type_name)
			if current_type_name in names else len(names))
		type_choice.pack(fill="x", pady=(6, 12))

		result = {"accepted": False, "name": None}

		def accept():
			index = type_choice.current()
			if not 0 <= index < len(choices):
				messagebox.showerror(
					"Type de connexion invalide",
					"Choisissez un type ou Aucun.", parent=dialog)
				return
			result["accepted"] = True
			if index < len(names):
				result["name"] = names[index]
			dialog.destroy()

		buttons = ttk.Frame(content)
		buttons.pack(fill="x")
		ttk.Button(buttons, text=button_label, command=accept).pack(
			side="right")
		ttk.Button(
			buttons, text="Annuler", command=dialog.destroy).pack(
				side="right", padx=(0, 8))
		dialog.bind("<Return>", lambda _event: accept())
		dialog.bind("<Escape>", lambda _event: dialog.destroy())
		dialog.protocol("WM_DELETE_WINDOW", dialog.destroy)
		self.position_window_at_pointer(dialog, *self.root.winfo_pointerxy())
		dialog.grab_set()
		type_choice.focus_set()
		self.root.wait_window(dialog)
		return result["accepted"], result["name"]

	def edge_endpoint_lane(self, edge_index, endpoint_key):
		if edge_index is None:
			return 0, False
		endpoint = self.edges[edge_index][endpoint_key]
		group = [
			index for index, edge in enumerate(self.edges)
			if edge[endpoint_key] == endpoint]
		if len(group) < 2:
			return 0, False
		group.sort(key=self.edge_display_key)
		direction = "outputs" if endpoint_key == "source" else "inputs"
		position = self.port_position(endpoint, direction)
		node = self.nodes[endpoint["node"]]
		normal_x = position[0] - node["x"]
		lane_direction = -1 if normal_x < 0 else 1
		offset = (
			group.index(edge_index) - (len(group) - 1) / 2) * 12 * lane_direction
		return offset, True

	def edge_display_key(self, edge_index):
		edge = self.edges[edge_index]
		source_x, source_y = self.port_position(edge["source"], "outputs")
		target_x, target_y = self.port_position(edge["target"], "inputs")
		return (
			source_y, source_x, target_y, target_x,
			str(edge["source"]["node"]), str(edge["source"]["port"]),
			str(edge["target"]["node"]), str(edge["target"]["port"]),
			edge_index)

	def edge_pair_position(self, edge_index, source, target):
		if edge_index is None:
			return 0, 1
		pair = [
			index for index, edge in enumerate(self.edges)
			if (edge["source"]["node"] == source["node"]
				and edge["target"]["node"] == target["node"])]
		pair.sort(key=self.edge_display_key)
		return pair.index(edge_index), len(pair)

	def on_click(self, event):
		item = self.canvas.find_withtag("current")
		node_id = self.node_from_item(item[0]) if item else None
		if not self.connecting and event.state & 0x0008 and item:
			port = self.port_from_item(item[0])
			if port is not None:
				if self.selected_node != port["node"]:
					self.set_selected_node(port["node"])
					return
				self.moving_port = port
				self.port_drag_moved = False
				self.drag_node = None
				self.last_pos = None
				self.resizing_node = None
				self.resize_corner = None
				self.resize_anchor = None
				self.canvas.config(cursor="fleur")
				return
		if self.connecting:
			port = self.port_from_item(item[0]) if item else None
			if port is None:
				self.status_label.config(text="Pour connecter, cliquez sur un port de sortie.")
				return
			if self.connection_start is None:
				if port["direction"] != "output":
					self.status_label.config(text="Choisissez d'abord un port de sortie.")
					return
				self.connection_start = {
					"node": port["node"], "port": port["id"]}
				self.status_label.config(text="Sortie sélectionnée : cliquez sur une entrée.")
			elif port["direction"] != "input":
				self.status_label.config(text="Terminez sur un port d'entrée.")
			elif port["node"] == self.connection_start["node"]:
				self.status_label.config(text="La sortie et l'entrée doivent appartenir à deux objets différents.")
			else:
				source = self.connection_start
				target = {"node": port["node"], "port": port["id"]}
				if any(edge["source"] == source and edge["target"] == target
					   for edge in self.edges):
					self.status_label.config(
						text="Cette liaison existe déjà. Choisissez une autre entrée.")
				else:
					source_node = self.nodes[source["node"]]
					source_connection_type = (
						source_node.get("source_connection_type", "")
						if source_node.get("kind") == "source" else "")
					connection_type_name = (
						source_connection_type
						if any(item["name"] == source_connection_type
							   for item in self.connection_types)
						else None)
					if self.ask_connection_type and connection_type_name is None:
						accepted, connection_type_name = (
							self.choose_connection_type_for_edge(
								current_type_name=source_connection_type))
						if not accepted:
							self.status_label.config(
								text="Création annulée. Choisissez une entrée ou appuyez sur Échap.")
							return
					edge = {
						"source": source, "target": target,
						"color": "#000000", "style": "solid", "data_type": "",
						"input_connector": "", "output_connector": "",
						"connection_type": ""}
					if connection_type_name is not None:
						self.apply_connection_type_to_edge(
							edge, connection_type_name)
					self.edges.append(edge)
					self.is_dirty = True
					self.draw_edges()
					self.connecting = False
					self.connection_start = None
					self.canvas.config(cursor="")
					self.status_label.config(text="")
			return
		if node_id is None:
			self.set_selected_node(None)
			return

		tags = self.canvas.gettags(item[0])
		handle = next((tag for tag in tags if tag.startswith("resize:")), None)
		self.set_selected_node(node_id)
		if handle and event.state & 0x0004:
			corner = handle.split(":")[2]
			self.begin_resize(node_id, corner)
		elif event.state & 0x0004:
			self.drag_node = None
			self.last_pos = None
		elif self.nodes[node_id].get("locked", False):
			self.drag_node = None
			self.last_pos = None
		else:
			self.drag_node = node_id
			self.last_pos = (event.x, event.y)

	def set_selected_node(self, node_id):
		self.selected_node = node_id
		self.draw_resize_handles()

	def begin_resize(self, node_id, corner):
		node = self.nodes[node_id]
		if node.get("kind") == "source":
			return
		self.resizing_node = node_id
		self.resize_corner = corner
		self.drag_node = None
		self.last_pos = None
		if corner in ("nw", "ne", "se", "sw"):
			horizontal_sign = -1 if "w" in corner else 1
			vertical_sign = -1 if "n" in corner else 1
			self.resize_anchor = (
				node["x"] - horizontal_sign * node["width"] / 2,
				node["y"] - vertical_sign * node["height"] / 2)
		elif corner in ("e", "w"):
			horizontal_sign = 1 if corner == "e" else -1
			self.resize_anchor = (
				node["x"] - horizontal_sign * node["width"] / 2, node["y"])
		else:
			vertical_sign = 1 if corner == "s" else -1
			self.resize_anchor = (
				node["x"], node["y"] - vertical_sign * node["height"] / 2)

	def resize_node(self, event):
		node = self.nodes[self.resizing_node]
		if node.get("kind") == "source":
			self.resizing_node = None
			return
		old_geometry = (node["x"], node["y"], node["width"], node["height"])
		anchor_x, anchor_y = self.resize_anchor
		corner = self.resize_corner
		if corner in ("nw", "ne", "se", "sw"):
			horizontal_sign = -1 if "w" in corner else 1
			vertical_sign = -1 if "n" in corner else 1
			width = max(20, min(500, round((event.x - anchor_x) * horizontal_sign)))
			height = max(20, min(500, round((event.y - anchor_y) * vertical_sign)))
			node["width"], node["height"] = width, height
			node["x"] = anchor_x + horizontal_sign * width / 2
			node["y"] = anchor_y + vertical_sign * height / 2
		elif corner in ("e", "w"):
			horizontal_sign = 1 if corner == "e" else -1
			width = max(20, min(500, round((event.x - anchor_x) * horizontal_sign)))
			node["width"] = width
			node["x"] = anchor_x + horizontal_sign * width / 2
		else:
			vertical_sign = 1 if corner == "s" else -1
			height = max(20, min(500, round((event.y - anchor_y) * vertical_sign)))
			node["height"] = height
			node["y"] = anchor_y + vertical_sign * height / 2
		self.constrain_node_to_canvas(node)
		if old_geometry != (node["x"], node["y"], node["width"], node["height"]):
			self.is_dirty = True
		self.redraw_node(self.resizing_node)

	def move_port(self, event):
		moving_port = self.moving_port
		node = self.nodes.get(moving_port["node"])
		if node is None:
			self.moving_port = None
			self.port_drag_moved = False
			return
		ports = node[moving_port["direction"] + "s"]
		port = next(
			(port for port in ports if port["id"] == moving_port["id"]), None)
		if port is None:
			self.moving_port = None
			self.port_drag_moved = False
			return
		position = self.nearest_perimeter_position(node, event.x, event.y)
		if port.get("position") != position:
			port["position"] = position
			self.port_drag_moved = True
			self.is_dirty = True
			self.redraw_node(moving_port["node"])

	def on_drag(self, event):
		if self.moving_port is not None:
			self.move_port(event)
			return
		if self.resizing_node is not None:
			self.resize_node(event)
			return
		if self.drag_node is None or self.last_pos is None or self.connecting:
			return
		node = self.nodes[self.drag_node]
		if node.get("locked", False):
			self.drag_node = None
			self.last_pos = None
			return
		dx, dy = event.x - self.last_pos[0], event.y - self.last_pos[1]
		if dx == 0 and dy == 0:
			return
		old_x, old_y = node["x"], node["y"]
		old_width, old_height = node["width"], node["height"]
		node["x"] += dx
		node["y"] += dy
		self.constrain_node_to_canvas(node)
		dx, dy = node["x"] - old_x, node["y"] - old_y
		self.last_pos = (event.x, event.y)
		if dx == 0 and dy == 0 and (
				old_width, old_height) == (node["width"], node["height"]):
			return
		if (old_width, old_height) != (node["width"], node["height"]):
			self.redraw_node(self.drag_node)
		else:
			self.canvas.move(node["shape_item"], dx, dy)
			self.canvas.move(node["text"], dx, dy)
			self.canvas.move(f"node-port:{self.drag_node}", dx, dy)
			self.canvas.move(f"node-logic:{self.drag_node}", dx, dy)
			self.draw_edges()
		self.is_dirty = True
		if self.selected_node == self.drag_node:
			self.draw_resize_handles()

	def on_release(self, _event):
		moving_port = self.moving_port
		if moving_port is not None and self.port_drag_moved:
			if self.settle_ports_after_drag(moving_port):
				self.is_dirty = True
				self.redraw_node(moving_port["node"])
		self.drag_node = None
		self.last_pos = None
		self.moving_port = None
		self.port_drag_moved = False
		self.resizing_node = None
		self.resize_corner = None
		self.resize_anchor = None
		self.canvas.config(cursor="crosshair" if self.connecting else "")

	def open_properties(self, event):
		item = self.canvas.find_withtag("current")
		if not item:
			return
		canvas_item = item[0]
		node_id = self.node_from_item(canvas_item)
		if node_id is not None:
			self.edit_properties("node", node_id, (event.x_root, event.y_root))
			return
		for tag in self.canvas.gettags(canvas_item):
			if tag.startswith("edge:"):
				edge_index = int(tag.split(":")[1])
				if edge_index < len(self.edges):
					self.edit_properties(
						"edge", edge_index, (event.x_root, event.y_root))
				return

	def node_from_item(self, item):
		for tag in self.canvas.gettags(item):
			if tag.startswith("node:"):
				return int(tag.split(":")[1])
		return None

	def port_from_item(self, item):
		for tag in self.canvas.gettags(item):
			if tag.startswith("port:"):
				_, node_id, direction, port_id = tag.split(":")
				return {
					"node": int(node_id), "direction": direction, "id": int(port_id)}
		return None

	def center(self, node_id):
		node = self.nodes[node_id]
		return node["x"], node["y"]

	def port_position(self, endpoint, direction):
		node = self.nodes[endpoint["node"]]
		port = next(port for port in node[direction] if port["id"] == endpoint["port"])
		return self.node_port_position(node, direction[:-1], port)

	def port_outward_normal(self, endpoint, direction):
		position = self.port_position(endpoint, direction)
		node = self.nodes[endpoint["node"]]
		port = next(
			item for item in node[direction] if item["id"] == endpoint["port"])
		if "position" not in port:
			return (1, 0) if direction == "outputs" else (-1, 0)
		if node["shape"] == "oval":
			normal_x = (position[0] - node["x"]) / (node["width"] / 2) ** 2
			normal_y = (position[1] - node["y"]) / (node["height"] / 2) ** 2
		else:
			if node["shape"] == "diamond":
				vertices = (
					(node["x"], node["y"] - node["height"] / 2),
					(node["x"] + node["width"] / 2, node["y"]),
					(node["x"], node["y"] + node["height"] / 2),
					(node["x"] - node["width"] / 2, node["y"]))
			else:
				vertices = (
					(node["x"] - node["width"] / 2, node["y"] - node["height"] / 2),
					(node["x"] + node["width"] / 2, node["y"] - node["height"] / 2),
					(node["x"] + node["width"] / 2, node["y"] + node["height"] / 2),
					(node["x"] - node["width"] / 2, node["y"] + node["height"] / 2))
			lengths = [
				math.dist(vertices[index], vertices[(index + 1) % len(vertices)])
				for index in range(len(vertices))]
			distance = (port["position"] % 1) * sum(lengths)
			for index, segment_length in enumerate(lengths):
				start = vertices[index]
				end = vertices[(index + 1) % len(vertices)]
				if distance <= segment_length:
					normal_x = end[1] - start[1]
					normal_y = start[0] - end[0]
					break
				distance -= segment_length
		length = math.hypot(normal_x, normal_y)
		return normal_x / length, normal_y / length

	def edge_route_points(
			self, edge, edge_index=None, routed_routes=None,
			routed_widths=None):
		source = edge["source"]
		target = edge["target"]
		source_offset, source_shared = self.edge_endpoint_lane(
			edge_index, "source")
		target_offset, target_shared = self.edge_endpoint_lane(
			edge_index, "target")
		x1, y1 = self.port_position(source, "outputs")
		x2, y2 = self.port_position(target, "inputs")
		source_stub = self.port_route_stub(
			source, "outputs", source_offset, source_shared)
		target_stub = tuple(reversed(self.port_route_stub(
			target, "inputs", target_offset, target_shared)))
		start = source_stub[-1]
		goal = target_stub[0]
		routed_routes = routed_routes or ()
		route_width = self.edge_display_width(edge)
		path = self.find_orthogonal_route(
			start, goal, routed_routes, route_width=route_width,
			routed_widths=routed_widths)
		if path is None and routed_routes:
			path = self.find_orthogonal_route(
				start, goal, routed_routes, allow_overlaps=True,
				route_width=route_width, routed_widths=routed_widths)
		if path is None:
			path = [start, goal]
		points = self.simplify_route_points(
			list(source_stub) + path[1:-1] + list(target_stub))
		return self.bound_edge_points(tuple(
			coordinate for point in points for coordinate in point))

	def port_route_stub(self, endpoint, direction, offset, shared):
		position = self.port_position(endpoint, direction)
		normal_x, normal_y = self.port_outward_normal(endpoint, direction)
		node = self.nodes[endpoint["node"]]
		padding = 6
		left = node["x"] - node["width"] / 2 - padding
		right = node["x"] + node["width"] / 2 + padding
		top = node["y"] - node["height"] / 2 - padding
		bottom = node["y"] + node["height"] / 2 + padding
		fan_offset = offset if shared else 0
		exit_distances = []
		if normal_x > 0:
			exit_distances.append(
				(right - position[0] + normal_y * fan_offset) / normal_x)
		elif normal_x < 0:
			exit_distances.append(
				(left - position[0] + normal_y * fan_offset) / normal_x)
		if normal_y > 0:
			exit_distances.append(
				(bottom - position[1] - normal_x * fan_offset) / normal_y)
		elif normal_y < 0:
			exit_distances.append(
				(top - position[1] - normal_x * fan_offset) / normal_y)
		distance = max(16, min(exit_distances) + 2)
		branch = (
			position[0] + normal_x * distance - normal_y * fan_offset,
			position[1] + normal_y * distance + normal_x * fan_offset)
		return position, branch

	def find_orthogonal_route(
			self, start, goal, routed_routes, allow_overlaps=False,
			route_width=None, routed_widths=None):
		padding = 6
		link_spacing = getattr(self, "link_spacing", 2)
		obstacles = [
			(node["x"] - node["width"] / 2 - padding,
			 node["y"] - node["height"] / 2 - padding,
			 node["x"] + node["width"] / 2 + padding,
			 node["y"] + node["height"] / 2 + padding)
			for node in self.nodes.values()]
		x_values = {start[0], goal[0]}
		y_values = {start[1], goal[1]}
		canvas_width = self.canvas.winfo_width()
		canvas_height = self.canvas.winfo_height()
		if canvas_width > 4:
			x_values.update((2, canvas_width - 2))
		if canvas_height > 4:
			y_values.update((2, canvas_height - 2))
		for left, top, right, bottom in obstacles:
			x_values.update((left, right))
			y_values.update((top, bottom))
		for route_index, route in enumerate(routed_routes):
			existing_width = (
				routed_widths[route_index]
				if routed_widths is not None and route_index < len(routed_widths)
				else 2)
			route_separation = link_spacing
			if route_width is not None:
				route_separation += (route_width + existing_width) / 2
			for index in range(0, len(route) - 2, 2):
				x1, y1, x2, y2 = route[index:index + 4]
				x_values.update((x1, x2))
				y_values.update((y1, y2))
				if y1 == y2:
					y_values.update((
						y1 - route_separation, y1 + route_separation))
				elif x1 == x2:
					x_values.update((
						x1 - route_separation, x1 + route_separation))
		x_coordinates = sorted(x_values)
		y_coordinates = sorted(y_values)
		x_indices = {coordinate: index
					 for index, coordinate in enumerate(x_coordinates)}
		y_indices = {coordinate: index
					 for index, coordinate in enumerate(y_coordinates)}
		start_state = (x_indices[start[0]], y_indices[start[1]], 2)
		goal_position = (x_indices[goal[0]], y_indices[goal[1]])

		def point_is_clear(point):
			x, y = point
			return not any(
				left < x < right and top < y < bottom
				for left, top, right, bottom in obstacles)

		def segment_is_clear(first, second):
			x1, y1 = first
			x2, y2 = second
			for left, top, right, bottom in obstacles:
				if y1 == y2:
					if (top < y1 < bottom
							and min(x1, x2) < right and max(x1, x2) > left):
						return False
				elif x1 == x2:
					if (left < x1 < right
							and min(y1, y2) < bottom and max(y1, y2) > top):
						return False
				else:
					return False
			return (
				allow_overlaps or not self.routes_are_too_close(
					first, second, routed_routes, link_spacing, route_width,
					routed_widths))

		start_point = start
		goal_point = goal
		if not point_is_clear(start_point) or not point_is_clear(goal_point):
			return None
		queue = []
		start_heuristic = (
			abs(start[0] - goal[0]) + abs(start[1] - goal[1]))
		heapq.heappush(queue, (start_heuristic, 0, *start_state))
		costs = {start_state: 0}
		parents = {}
		found_state = None
		while queue:
			_, cost, x_index, y_index, direction = heapq.heappop(queue)
			state = (x_index, y_index, direction)
			if cost != costs.get(state):
				continue
			if (x_index, y_index) == goal_position:
				found_state = state
				break
			current = (
				x_coordinates[x_index], y_coordinates[y_index])
			for next_direction, next_indices in (
					(0, (x_index - 1, y_index)),
					(0, (x_index + 1, y_index)),
					(1, (x_index, y_index - 1)),
					(1, (x_index, y_index + 1))):
				next_x, next_y = next_indices
				if (next_x < 0 or next_x >= len(x_coordinates)
						or next_y < 0 or next_y >= len(y_coordinates)):
					continue
				next_point = (
					x_coordinates[next_x], y_coordinates[next_y])
				if (not point_is_clear(next_point)
						or not segment_is_clear(current, next_point)):
					continue
				distance = (
					abs(next_point[0] - current[0])
					+ abs(next_point[1] - current[1]))
				crossings = self.count_route_crossings(
					current, next_point, routed_routes, goal)
				overlap_penalty = 0
				if (allow_overlaps and self.routes_are_too_close(
						current, next_point, routed_routes, link_spacing,
						route_width, routed_widths)):
					overlap_penalty = 1000
				next_cost = cost + distance + crossings * 120 + overlap_penalty
				if direction != 2 and direction != next_direction:
					next_cost += 8
				next_state = (next_x, next_y, next_direction)
				if next_cost >= costs.get(next_state, float("inf")):
					continue
				costs[next_state] = next_cost
				parents[next_state] = state
				heuristic = (
					abs(next_point[0] - goal[0])
					+ abs(next_point[1] - goal[1]))
				heapq.heappush(
					queue, (next_cost + heuristic, next_cost, *next_state))
		if found_state is None:
			return None
		path = []
		state = found_state
		while True:
			path.append((
				x_coordinates[state[0]], y_coordinates[state[1]]))
			if state == start_state:
				break
			state = parents[state]
		return list(reversed(path))

	def routes_are_too_close(
			self, first, second, routes, separation, route_width=None,
			route_widths=None):
		x1, y1 = first
		x2, y2 = second
		for route_index, route in enumerate(routes):
			minimum_distance = separation
			if route_width is not None:
				existing_width = (
					route_widths[route_index]
					if route_widths is not None
					and route_index < len(route_widths) else 2)
				minimum_distance += (route_width + existing_width) / 2
			for index in range(0, len(route) - 2, 2):
				x3, y3, x4, y4 = route[index:index + 4]
				if y1 == y2 and y3 == y4:
					overlap = min(max(x1, x2), max(x3, x4)) - max(
						min(x1, x2), min(x3, x4))
					if overlap > 0 and abs(y1 - y3) < minimum_distance:
						return True
				elif x1 == x2 and x3 == x4:
					overlap = min(max(y1, y2), max(y3, y4)) - max(
						min(y1, y2), min(y3, y4))
					if overlap > 0 and abs(x1 - x3) < minimum_distance:
						return True
		return False

	def count_route_crossings(self, first, second, routes, route_goal):
		x1, y1 = first
		x2, y2 = second
		intersections = set()
		for route in routes:
			for index in range(0, len(route) - 2, 2):
				x3, y3, x4, y4 = route[index:index + 4]
				if y1 == y2 and y3 != y4:
					if min(y3, y4) < y1 < max(y3, y4):
						cross_x = x3 + (
							(x4 - x3) * (y1 - y3) / (y4 - y3))
						intersection = (cross_x, y1)
						if (min(x1, x2) <= cross_x <= max(x1, x2)
								and intersection != first
								and intersection != route_goal):
							intersections.add(intersection)
				elif x1 == x2 and x3 != x4:
					if min(x3, x4) < x1 < max(x3, x4):
						cross_y = y3 + (
							(y4 - y3) * (x1 - x3) / (x4 - x3))
						intersection = (x1, cross_y)
						if (min(y1, y2) <= cross_y <= max(y1, y2)
								and intersection != first
								and intersection != route_goal):
							intersections.add(intersection)
		return len(intersections)

	def simplify_route_points(self, points):
		simplified = []
		for point in points:
			if simplified and point == simplified[-1]:
				continue
			while len(simplified) >= 2:
				first, middle = simplified[-2:]
				if ((first[0] == middle[0] == point[0])
						or (first[1] == middle[1] == point[1])):
					simplified.pop()
				else:
					break
			simplified.append(point)
		return simplified

	def bound_edge_points(self, points):
		canvas_width = self.canvas.winfo_width()
		canvas_height = self.canvas.winfo_height()
		if canvas_width <= 4 or canvas_height <= 4:
			return points
		bounded = []
		for index in range(0, len(points), 2):
			bounded.extend((
				max(2, min(points[index], canvas_width - 2)),
				max(2, min(points[index + 1], canvas_height - 2))))
		return tuple(bounded)

	def draw_edges(self):
		self.refresh_filter_choices()
		routes = [None] * len(self.edges)
		routed_routes = []
		routed_widths = []
		for index in sorted(range(len(self.edges)), key=self.edge_display_key):
			route = self.edge_route_points(
				self.edges[index], index, routed_routes, routed_widths)
			routes[index] = route
			routed_routes.append(route)
			routed_widths.append(self.edge_display_width(self.edges[index]))
		label_boxes = []
		for node_id in self.nodes:
			self.draw_ports(node_id, routes, label_boxes)
		self.canvas.delete("edge")
		for index in sorted(range(len(self.edges)), key=self.edge_display_key):
			edge = self.edges[index]
			points = routes[index]
			dash = {
				"solid": (), "dash": (7, 4), "dot": (2, 3),
				"alternate": (7, 4, 2, 4)}[edge["style"]]
			parts = self.edge_segments_avoiding_labels(
				points, label_boxes, self.edge_display_width(edge))
			for part_index, part in enumerate(parts):
				self.canvas.create_line(
					*part, fill=self.edge_display_color(edge),
					width=self.edge_display_width(edge), dash=dash,
					arrow="last" if part_index == len(parts) - 1 else "none",
					tags=("edge", f"edge:{index}"))
		for node_id in self.nodes:
			self.canvas.tag_raise(f"node:{node_id}")
		self.refresh_edge_list()


if __name__ == "__main__":
	app = tk.Tk()
	ObjectGraph(app)
	app.mainloop()
