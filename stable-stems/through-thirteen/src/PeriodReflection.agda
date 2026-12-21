{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PeriodReflection where

-- A marked period-n lift and an n-torsion kernel suffice to reflect
-- period n. No enumeration of the whole source is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import BinaryExponent using (times)
open IsGroupHom

module Reflect {A G K : Group₀} (ca : Comm A) (cg : Comm G)
  (f : GroupHom A G) (k : GroupEquiv K (kerGroup f))
  (m : ℕ) (let n = suc (suc m)) (kill : (u : fst K) → Period n A (fst (fst (fst k) u)))
  (e : GroupEquiv (ℤGroup/ n) (Torsion.group G cg n))
  (w : fst A) (period : Period n A w) (mark : fst f w ≡ fst (fst (fst e) fone)) where
  private
    module X = GroupStr (snd A)
    module V = GroupStr (snd G)
    module S = Torsion G cg n
    module E = Chart (suc m) S.group e
    module N = Torsion A ca n
    include : GroupHom S.group G
    include = fst , makeIsGroupHom λ _ _ → refl

    opaque
      kernel : (x : fst A) → isInKer f x → Period n A x
      kernel x p = cong (pos n ℤ[ A ]·_) (sym (cong fst (secEq (fst k) (x , p))))
        ∙ kill (invEq (fst k) (x , p))

  opaque
    difference : (x y : fst A) → fst f x ≡ fst f y →
      pos n ℤ[ A ]· x ≡ pos n ℤ[ A ]· y
    difference x y p = GroupTheory.·CancelR A (X.inv (fst N.scale y))
      (cong (fst N.scale x X.·_) (sym (presinv (snd N.scale) y))
        ∙ sym (pres· (snd N.scale) _ _)
        ∙ kernel (x X.· X.inv y) (pres· (snd f) _ _
          ∙ cong₂ V._·_ p (presinv (snd f) y) ∙ V.·InvR _)
        ∙ sym (X.·InvR _))

    reflect : (x : fst A) → Period n G (fst f x) → Period n A x
    reflect x p = difference x (pos i ℤ[ A ]· w)
      (sym (homPresℤ· f w (pos i) ∙ cong (pos i ℤ[ G ]·_) mark
        ∙ sym (homPresℤ· include E.generator (pos i)) ∙ cong fst (E.generates y)))
      ∙ times A i n w period
      where
      y : fst S.group
      y = fst f x , p
      i : ℕ
      i = fst (invEq (fst e) y)
