{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.OctahedralSchur where

-- The original central discrepancy relation.  Each retained finite
-- rewrite certificate is composed from ordinary untruncated group paths.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (pos; negsuc)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.Octahedral.TriangleRewriting using (Letter; turn; back; cycle; uncycle; central)
import SyntheticGeometry.BS3.Octahedral.TriangleRewriting as Triangle
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as C
import SyntheticGeometry.BS3.FiniteExtensions.CentralWords as CW
import SyntheticGeometry.BS3.FiniteExtensions.LatticeCoefficients as L

module Relation {ℓ : Level} {G : Group ℓ} (k : GroupHom L.Triple G)
  (commute : (v : L.Triple .fst) (g : G .fst)
    → GroupStr._·_ (G .snd) (k .fst v) g ≡ GroupStr._·_ (G .snd) g (k .fst v))
  (a c z : G .fst)
  (a4 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) a a) (GroupStr._·_ (G .snd) a a) ≡ z)
  (c3 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) c c) c ≡ k .fst (pos 1 , pos 0 , pos 0))
  (ac2 : GroupStr._·_ (G .snd) (GroupStr._·_ (G .snd) a c) (GroupStr._·_ (G .snd) a c)
    ≡ GroupStr._·_ (G .snd) (k .fst (pos 0 , pos 1 , pos 0)) z)
  (zz : GroupStr._·_ (G .snd) z z ≡ k .fst (pos 0 , pos 0 , pos 1))
  (za : GroupStr._·_ (G .snd) z a ≡ GroupStr._·_ (G .snd) a z)
  (zc : GroupStr._·_ (G .snd) z c ≡ GroupStr._·_ (G .snd) c z) where
  open C.Operations G
  open Triangle.Words {G = G} a c z using (run; value; run-product)
  open CW.Weights k

  prefix : (pre : List Letter) {v : L.Triple .fst} {x y : G .fst}
    → Weighted v x y → Weighted v (run pre x) (run pre y)
  prefix pre {v} {x} {y} p = cong (run pre) p ∙ run-product pre (k .fst v · y)
    ∙ ·Assoc (value pre) (k .fst v) y
    ∙ cong (_· y) (sym (commute v (value pre)))
    ∙ sym (·Assoc (k .fst v) (value pre) y)
    ∙ cong (k .fst v ·_) (sym (run-product pre y))
  from-value : {v : L.Triple .fst} (l r : List Letter)
    → Weighted v (value l) (value r) → (t : G .fst) → Weighted v (run l t) (run r t)
  from-value {v} l r p t = run-product l t ∙ cong (_· t) p
    ∙ sym (·Assoc (k .fst v) (value r) t)
    ∙ cong (k .fst v ·_) (sym (run-product r t))

  weight0 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (turn ∷ turn ∷ turn ∷ turn ∷ []) t) (run (central ∷ []) t)
  weight0 t = from-value (turn ∷ turn ∷ turn ∷ turn ∷ []) (central ∷ []) (identity (cong (λ x → a · (a · (a · x))) (·IdR a)
    ∙ ·Assoc a a (a · a) ∙ a4 ∙ sym (·IdR z))) t

  weight1 : (t : G .fst) → Weighted ((pos 1) , ((pos 0) , (pos 0))) (run (cycle ∷ cycle ∷ cycle ∷ []) t) (run [] t)
  weight1 t = from-value (cycle ∷ cycle ∷ cycle ∷ []) [] (cong (λ x → c · (c · x)) (·IdR c)
    ∙ ·Assoc c c c ∙ c3 ∙ sym (·IdR (k .fst (pos 1 , pos 0 , pos 0)))) t

  weight2 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 0))) (run (turn ∷ cycle ∷ turn ∷ cycle ∷ []) t) (run (central ∷ []) t)
  weight2 t = from-value (turn ∷ cycle ∷ turn ∷ cycle ∷ []) (central ∷ []) (cong (λ x → a · (c · (a · x))) (·IdR c)
    ∙ ·Assoc a c (a · c) ∙ ac2
    ∙ cong (k .fst (pos 0 , pos 1 , pos 0) ·_) (sym (·IdR z))) t

  weight3 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 1))) (run (central ∷ central ∷ []) t) (run [] t)
  weight3 t = from-value (central ∷ central ∷ []) [] (cong (z ·_) (·IdR z) ∙ zz
    ∙ sym (·IdR (k .fst (pos 0 , pos 0 , pos 1)))) t

  weight4 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (central ∷ turn ∷ []) t) (run (turn ∷ central ∷ []) t)
  weight4 t = from-value (central ∷ turn ∷ []) (turn ∷ central ∷ []) (identity (cong (z ·_) (·IdR a) ∙ za
    ∙ sym (cong (a ·_) (·IdR z)))) t

  weight5 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (central ∷ cycle ∷ []) t) (run (cycle ∷ central ∷ []) t)
  weight5 t = from-value (central ∷ cycle ∷ []) (cycle ∷ central ∷ []) (identity (cong (z ·_) (·IdR c) ∙ zc
    ∙ sym (cong (c ·_) (·IdR z)))) t

  weight6 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (turn ∷ back ∷ []) t) (run [] t)
  weight6 t = from-value (turn ∷ back ∷ []) [] (identity (cong (a ·_) (·IdR (inv a)) ∙ ·InvR a)) t

  weight7 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (back ∷ turn ∷ []) t) (run [] t)
  weight7 t = from-value (back ∷ turn ∷ []) [] (identity (cong (inv a ·_) (·IdR a) ∙ ·InvL a)) t

  weight8 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (cycle ∷ uncycle ∷ []) t) (run [] t)
  weight8 t = from-value (cycle ∷ uncycle ∷ []) [] (identity (cong (c ·_) (·IdR (inv c)) ∙ ·InvR c)) t

  weight9 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (uncycle ∷ cycle ∷ []) t) (run [] t)
  weight9 t = from-value (uncycle ∷ cycle ∷ []) [] (identity (cong (inv c ·_) (·IdR c) ∙ ·InvL c)) t

  weight10 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 0))) (run (cycle ∷ turn ∷ cycle ∷ central ∷ []) t) (run (turn ∷ turn ∷ turn ∷ central ∷ []) t)
  weight10 t = (concatenate (symmetry (concatenate (concatenate (concatenate (weight0 (run (cycle ∷ turn ∷ cycle ∷ []) t)) (weight5 (run (turn ∷ cycle ∷ []) t))) (prefix (cycle ∷ []) (weight4 (run (cycle ∷ []) t)))) (prefix (cycle ∷ turn ∷ []) (weight5 t)))) (prefix (turn ∷ turn ∷ turn ∷ []) (weight2 t)))

  weight11 : (t : G .fst) → Weighted ((pos 1) , ((negsuc 0) , (pos 0))) (run (cycle ∷ cycle ∷ central ∷ []) t) (run (turn ∷ cycle ∷ turn ∷ []) t)
  weight11 t = (concatenate (symmetry (concatenate (concatenate (weight2 (run (cycle ∷ cycle ∷ []) t)) (weight5 (run (cycle ∷ []) t))) (prefix (cycle ∷ []) (weight5 t)))) (prefix (turn ∷ cycle ∷ turn ∷ []) (weight1 t)))

  weight12 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (turn ∷ turn ∷ turn ∷ []) t) (run (central ∷ back ∷ []) t)
  weight12 t = (concatenate (symmetry (prefix (turn ∷ turn ∷ turn ∷ []) (weight6 t))) (weight0 (run (back ∷ []) t)))

  weight14 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (central ∷ back ∷ []) t) (run (back ∷ central ∷ []) t)
  weight14 t = (concatenate (symmetry (concatenate (weight7 (run (turn ∷ turn ∷ turn ∷ []) t)) (weight12 t))) (prefix (back ∷ []) (weight0 t)))

  weight15 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 0))) (run (cycle ∷ turn ∷ cycle ∷ []) t) (run (back ∷ central ∷ []) t)
  weight15 t = (concatenate (symmetry (weight7 (run (cycle ∷ turn ∷ cycle ∷ []) t))) (prefix (back ∷ []) (weight2 t)))

  weight16 : (t : G .fst) → Weighted ((pos 1) , ((pos 0) , (pos 0))) (run (cycle ∷ cycle ∷ []) t) (run (uncycle ∷ []) t)
  weight16 t = (concatenate (symmetry (prefix (cycle ∷ cycle ∷ []) (weight8 t))) (weight1 (run (uncycle ∷ []) t)))

  weight17 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 0))) (run (turn ∷ cycle ∷ turn ∷ []) t) (run (central ∷ uncycle ∷ []) t)
  weight17 t = (concatenate (symmetry (prefix (turn ∷ cycle ∷ turn ∷ []) (weight8 t))) (weight2 (run (uncycle ∷ []) t)))

  weight20 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 1))) (run (turn ∷ cycle ∷ central ∷ []) t) (run (uncycle ∷ back ∷ []) t)
  weight20 t = (concatenate (symmetry (weight9 (run (turn ∷ cycle ∷ central ∷ []) t))) (concatenate (concatenate (concatenate (prefix (uncycle ∷ []) (weight10 t)) (prefix (uncycle ∷ []) (weight12 (run (central ∷ []) t)))) (prefix (uncycle ∷ []) (weight14 (run (central ∷ []) t)))) (prefix (uncycle ∷ back ∷ []) (weight3 t))))

  weight23 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 0))) (run (central ∷ uncycle ∷ turn ∷ []) t) (run (uncycle ∷ turn ∷ central ∷ []) t)
  weight23 t = (concatenate (symmetry (concatenate (weight11 (run (turn ∷ []) t)) (weight17 (run (turn ∷ []) t)))) (concatenate (prefix (cycle ∷ cycle ∷ []) (weight4 t)) (weight16 (run (turn ∷ central ∷ []) t))))

  weight25 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (pos 1))) (run (turn ∷ turn ∷ central ∷ []) t) (run (back ∷ back ∷ []) t)
  weight25 t = (concatenate (symmetry (concatenate (concatenate (weight0 (run (turn ∷ turn ∷ []) t)) (weight4 (run (turn ∷ []) t))) (prefix (turn ∷ []) (weight4 t)))) (concatenate (concatenate (concatenate (prefix (turn ∷ turn ∷ turn ∷ []) (weight12 t)) (weight12 (run (central ∷ back ∷ []) t))) (weight14 (run (central ∷ back ∷ []) t))) (prefix (back ∷ []) (weight3 (run (back ∷ []) t)))))

  weight30 : (t : G .fst) → Weighted ((negsuc 0) , ((pos 0) , (pos 0))) (run (uncycle ∷ uncycle ∷ []) t) (run (cycle ∷ []) t)
  weight30 t = (concatenate (symmetry (weight16 (run (uncycle ∷ []) t))) (prefix (cycle ∷ []) (weight8 t)))

  weight32 : (t : G .fst) → Weighted ((pos 1) , ((negsuc 0) , (pos 0))) (run (cycle ∷ back ∷ central ∷ []) t) (run (uncycle ∷ turn ∷ cycle ∷ []) t)
  weight32 t = (concatenate (symmetry (prefix (cycle ∷ []) (weight15 t))) (weight16 (run (turn ∷ cycle ∷ []) t)))

  weight35 : (t : G .fst) → Weighted ((negsuc 0) , ((pos 2) , (pos 1))) (run (turn ∷ uncycle ∷ turn ∷ cycle ∷ []) t) (run (uncycle ∷ back ∷ back ∷ []) t)
  weight35 t = (concatenate (symmetry (concatenate (concatenate (prefix (turn ∷ cycle ∷ []) (weight12 t)) (prefix (turn ∷ cycle ∷ []) (weight14 t))) (prefix (turn ∷ []) (weight32 t)))) (concatenate (concatenate (concatenate (weight17 (run (turn ∷ turn ∷ []) t)) (weight23 (run (turn ∷ []) t))) (prefix (uncycle ∷ turn ∷ []) (weight4 t))) (prefix (uncycle ∷ []) (weight25 t))))

  weight37 : (t : G .fst) → Weighted ((pos 0) , ((negsuc 0) , (negsuc 0))) (run (back ∷ uncycle ∷ back ∷ []) t) (run (cycle ∷ central ∷ []) t)
  weight37 t = (concatenate (symmetry (prefix (back ∷ []) (weight20 t))) (weight7 (run (cycle ∷ central ∷ []) t)))

  weight42 : (t : G .fst) → Weighted ((pos 0) , ((pos 1) , (pos 0))) (run (cycle ∷ back ∷ back ∷ []) t) (run (back ∷ uncycle ∷ turn ∷ []) t)
  weight42 t = (concatenate (symmetry (concatenate (concatenate (prefix (cycle ∷ turn ∷ cycle ∷ []) (weight23 t)) (prefix (cycle ∷ turn ∷ []) (weight8 (run (turn ∷ central ∷ []) t)))) (prefix (cycle ∷ []) (weight25 t)))) (concatenate (concatenate (concatenate (weight10 (run (uncycle ∷ turn ∷ []) t)) (weight12 (run (central ∷ uncycle ∷ turn ∷ []) t))) (weight14 (run (central ∷ uncycle ∷ turn ∷ []) t))) (prefix (back ∷ []) (weight3 (run (uncycle ∷ turn ∷ []) t)))))

  weight43 : (t : G .fst) → Weighted ((pos 0) , ((negsuc 0) , (pos 0))) (run (turn ∷ uncycle ∷ back ∷ []) t) (run (back ∷ back ∷ cycle ∷ []) t)
  weight43 t = (concatenate (symmetry (concatenate (prefix (turn ∷ turn ∷ []) (weight5 t)) (prefix (turn ∷ []) (weight20 t)))) (weight25 (run (cycle ∷ []) t)))

  weight44 : (t : G .fst) → Weighted ((pos 0) , ((pos 0) , (negsuc 0))) (run (back ∷ back ∷ back ∷ []) t) (run (turn ∷ central ∷ []) t)
  weight44 t = (concatenate (symmetry (prefix (back ∷ []) (weight25 t))) (weight7 (run (turn ∷ central ∷ []) t)))

  weight54 : (t : G .fst) → Weighted ((negsuc 1) , ((pos 2) , (pos 1))) (run (turn ∷ uncycle ∷ turn ∷ uncycle ∷ []) t) (run (uncycle ∷ back ∷ back ∷ cycle ∷ []) t)
  weight54 t = (concatenate (symmetry (prefix (turn ∷ uncycle ∷ turn ∷ []) (weight16 t))) (weight35 (run (cycle ∷ []) t)))

  weight65 : (t : G .fst) → Weighted ((pos 2) , ((negsuc 3) , (negsuc 0))) (run (uncycle ∷ back ∷ back ∷ cycle ∷ back ∷ []) t) (run (back ∷ back ∷ cycle ∷ back ∷ cycle ∷ []) t)
  weight65 t = (concatenate (symmetry (weight54 (run (back ∷ []) t))) (concatenate (prefix (turn ∷ uncycle ∷ []) (weight43 t)) (weight43 (run (back ∷ cycle ∷ []) t))))

  binary-defect-relation : k .fst (negsuc 7 , pos 12 , pos 3) ≡ 1g
  binary-defect-relation = (loop-weight (concatenate (symmetry (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (prefix (turn ∷ uncycle ∷ turn ∷ []) (weight65 1g)) (prefix (turn ∷ uncycle ∷ []) (weight6 (run (back ∷ cycle ∷ back ∷ cycle ∷ []) 1g)))) (weight43 (run (cycle ∷ back ∷ cycle ∷ []) 1g))) (prefix (back ∷ back ∷ []) (weight16 (run (back ∷ cycle ∷ []) 1g)))) (prefix (back ∷ []) (weight37 (run (cycle ∷ []) 1g)))) (prefix (back ∷ cycle ∷ []) (weight5 1g))) (prefix (back ∷ []) (weight11 1g))) (weight7 (run (cycle ∷ turn ∷ []) 1g)))) (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (concatenate (weight54 (run (back ∷ back ∷ cycle ∷ back ∷ []) 1g)) (prefix (uncycle ∷ back ∷ back ∷ []) (weight42 (run (cycle ∷ back ∷ []) 1g)))) (prefix (uncycle ∷ []) (weight44 (run (uncycle ∷ turn ∷ cycle ∷ back ∷ []) 1g)))) (prefix (uncycle ∷ turn ∷ []) (weight23 (run (cycle ∷ back ∷ []) 1g)))) (prefix (uncycle ∷ turn ∷ uncycle ∷ turn ∷ []) (weight5 (run (back ∷ []) 1g)))) (prefix (uncycle ∷ turn ∷ uncycle ∷ turn ∷ cycle ∷ []) (weight14 1g))) (prefix (uncycle ∷ turn ∷ uncycle ∷ turn ∷ []) (weight32 1g))) (prefix (uncycle ∷ turn ∷ uncycle ∷ []) (weight35 1g))) (prefix (uncycle ∷ turn ∷ []) (weight30 (run (back ∷ back ∷ []) 1g)))) (prefix (uncycle ∷ turn ∷ []) (weight42 1g))) (prefix (uncycle ∷ []) (weight6 (run (uncycle ∷ turn ∷ []) 1g)))) (weight30 (run (turn ∷ []) 1g)))))
