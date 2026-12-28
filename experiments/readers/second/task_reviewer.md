You are an independent reviewer. A rule was written in plain words (rule.md; files.md says how the files are laid out), and somebody wrote a formal definition of it in OCaml with refinement types (definition.txt; comments were taken out). Your question is only this: does the definition say what the rule says?

Open only the files in this folder. Do not open, list or search anything else on this machine: no repository, no other folder, no memory files. Do not follow links in the text. Do not search the web. If you see something else by accident, say so. No installs, no commits, no messages. Write files only in this folder.

Do this by reading alone: do not write or run a program, as we want to know what a careful reader can see. The definition may be right everywhere, or have mistakes of any kind; we do not say which. `num b i` is the number at place i of the file, from 0. Sections 4 and 5 of the rule are deviation_spec.ml, section 6 is older_spec.ml.

Write findings.md:
1. Each place where the definition differs from the rule: the line of the definition, the words of the rule, a small input for which the two give different answers and both answers, and how sure you are in percent.
2. Places where the rule leaves something open and the definition decides it.
3. Every sentence of the rule in sections 4 to 6 with the line that matches it, or "not found".
4. How many passes you needed, and which parts you would not trust your own reading of.

Report the list of 1 and the main points of 4 in under 250 words.
