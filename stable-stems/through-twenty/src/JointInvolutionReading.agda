{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JointInvolutionReading where

-- Two observations killing the central involution of C₄ see at
-- most one joint nonzero value on (C₄ ⊕ C₂)[2]. A nonzero value
-- on either observation therefore fixes the second coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open IsGroupHom

M = C 4 ⊕ C 2
a b : fst M
a = fone , fzero
b = fzero , fone

module Along {G Y : Group₀} (e : GroupEquiv M G)
    (f : GroupHom G Y) (killed : Period 2 Y (fst f (fst (fst e) a))) where
  private
    module A = GroupStr (snd Y)
    module V = GroupStr (snd M)
    module Four = Chart 3 (C 4) idGroupEquiv
    h = compGroupHom (GroupEquiv→GroupHom e) f
    j : GroupHom (C 4) M
    j = (λ u → u , fzero) , makeIsGroupHom (λ _ _ → refl)
    q = compGroupHom j h
    abstract
      two : (x : fst (C 4)) → Period 2 Y (fst q x)
      two x = let d = fst x in cong (pos 2 ℤ[ Y ]·_)
        (cong (fst q) (sym (Four.generates x)) ∙ homPresℤ· q Four.generator (pos d))
        ∙ commute Y (fst q Four.generator) d ∙ cong (pos d ℤ[ Y ]·_) killed ∙ rUnitℤ· Y (pos d)
        where
        open import Cubical.Data.Nat using (ℕ; ·-comm)
        open import StemThree.TwoPrimaryReadout using (multiply)
        commute : (B : Group₀) (v : fst B) (d : ℕ) →
          pos 2 ℤ[ B ]· (pos d ℤ[ B ]· v) ≡ pos d ℤ[ B ]· (pos 2 ℤ[ B ]· v)
        commute B v d = sym (multiply B v 2 d) ∙ cong (λ n → pos n ℤ[ B ]· v) (·-comm 2 d)
          ∙ multiply B v d 2

      off : (x : fst (C 4)) → Period 2 (C 4) x → isInKer q x
      off x p = let v = Four.divide 1 2 refl x p in
        cong (fst q) (sym (snd v)) ∙ homPresℤ· q (fst v) (pos 2) ∙ two (fst v)

      last : (x : fst (C 4)) (y : fst (C 2)) → Period 2 (C 4) x →
        ¬ isInKer h (x , y) → y ≡ fone
      last x = ℤ/2-elim {A = λ y → Period 2 (C 4) x → ¬ isInKer h (x , y) → y ≡ fone}
        (λ t u → Empty.rec (u (off x t))) (λ _ _ → refl)

      read : (u : fst M) → Period 2 M u → fst h u ≡ fst h (fzero , snd u)
      read (x , y) t = cong (fst h) (≡-× (sym (GroupStr.·IdR (snd (C 4)) x))
        (sym (GroupStr.·IdL (snd (C 2)) y))) ∙ pres· (snd h) (x , fzero) (fzero , y)
        ∙ cong (A._· fst h (fzero , y)) (off x (cong fst t)) ∙ A.·IdL _

  coord = fst (fst (invGroupEquiv e))
  abstract
    value : (x : fst G) → Period 2 G x → fst f x ≡ fst h (fzero , snd (coord x))
    value x p = cong (fst f) (sym (secEq (fst e) x))
      ∙ read (coord x) (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) x p)

    bit : (x : fst G) → Period 2 G x → ¬ isInKer f x → snd (coord x) ≡ fone
    bit x p nz = last (fst (coord x)) _ (cong fst (send {n = 2}
      (GroupEquiv→GroupHom (invGroupEquiv e)) x p))
      (λ v → nz (cong (fst f) (sym (secEq (fst e) x)) ∙ v))

abstract
  separate : {G Y Z : Group₀} (e : GroupEquiv M G) (f : GroupHom G Y) (g : GroupHom G Z)
    (u v : fst G) → Period 2 Y (fst f (fst (fst e) a)) → Period 2 Z (fst g (fst (fst e) a))
    → Period 2 G v → ¬ isInKer g v → ¬ isInKer f u → isInKer g u → ¬ Period 2 G u
  separate e f g u v p q t live seen zero s = live (Along.value e g q v t
    ∙ cong (λ b → fst g (fst (fst e) (fzero , b))) (Along.bit e g q v t live
      ∙ sym (Along.bit e f p u s seen)) ∙ sym (Along.value e g q u s) ∙ zero)
