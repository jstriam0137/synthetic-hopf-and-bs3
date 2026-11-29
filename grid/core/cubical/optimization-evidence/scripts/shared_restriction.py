"""Install one neutral path-functoriality lemma for all selected source regions."""
from pathlib import Path
import subprocess
import sys

root=Path(sys.argv[1])
grades=list(map(int,sys.argv[2:]))
if not grades or len(set(grades))!=len(grades):
    raise ValueError("Supply distinct checked grades")
shared=root/"src/Hopf/Foundations/NormalizedSourceComposition.agda"
for grade in grades:
    subprocess.run([sys.executable,str(Path(__file__).with_name("restricted_composition.py")),
                    str(root),str(grade)],check=True)
    folder={8:"Boundary/Frames",7:"LocalOperators",6:"Refinement/Local",5:"Refinement/Local",4:"Refinement/Local"}[grade]
    target=root/f"src/Hopf/Carriers/{folder}/CarrierRefinementEvaluation{grade}.agda"
    contents=target.read_text()
    start=contents.index("private\n  restrictComposite :")
    end=contents.index("module Construction",start)
    definition=contents[start:end].removeprefix("private\n").rstrip()
    definition="\n".join(line.removeprefix("  ") for line in definition.splitlines())+"\n"
    if grade==grades[0]:
        text=shared.read_text()
        assert "restrictComposite :" not in text
        shared.write_text(text.rstrip()+"\n\n-- Restrict a fully specified comparison of composable paths.\n"+definition)
    else:
        assert definition in shared.read_text()
    contents=contents[:start]+contents[end:]
    old="Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)"
    assert contents.count(old)==1
    target.write_text(contents.replace(old,old[:-1]+"; restrictComposite)"))
