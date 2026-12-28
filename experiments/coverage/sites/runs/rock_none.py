from lithology_runs import run
q = ("Sandstone", "Sandstone", "Eocene", 12.0)
print("two rocks, one without group; two aquifers, one without name:")
print(run([(None, "QX", "ZZ"), ("GG", "QX", "ZZ")], [q, (None, "Rock", "Y", 20.0)]))
print(run([(None, "SANDSTONE", "ZZ"), ("GG", "SANDSTONE", "ZZ")], [(None, "Rock", None, 20.0), q]))
print("short words", run([("QQ", "CLAY AND SILT", "ZZ")], [("Sandstone", "Sandstone", "E", 12.0), ("Clay", "Clay", "E", 4.0)]))
print("part of a word", run([("QQ", "SAND", "ZZ")], [("Sandstone", "Sandstone", "E", 12.0), ("Alluvium", "Sand", "E", 22.0)]))
print("plural", run([("QQ", "SANDSTONES", "ZZ")], [("Sandstone", "Sandstone", "E", 12.0)]))
