{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleJamesTest where

-- Compare the twice-looped James-Hopf map with the Hopf homomorphism
-- on spheres. A triple suspension is represented by the same bottom
-- letter in all degrees.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed; north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedCofiber using (module Adjunction; module Additivity)
open import LowMooreAdjoint using (up; s; down; cancel)
open import DoubleBoundary using (raise)
open import SevenFibreHopf using (H; James; module Source; module Target)
open import SixBoundaryBasis using (e; triple)
open import LoopSquareNatural using (loop-ext)
open ST using (∣_∣₂)

module Level₃ (n : ℕ) (Y : Pointed₀) where
  x = S₊∙ (suc n)
  R = π'Gr n (Adjunction.loops 3 Y)
  A = π'Gr (suc (suc (suc n))) Y
  a = ST.setTruncIso (Adjunction.adj 3 {x} {Y})
  high = Iso.fun a
  low = Iso.inv a
  E = Additivity.raise 3 n Y

  abstract
    formula : (x : fst R) → high x ≡ fst E x
    formula = ST.elim (λ _ → ST.isSetPathImplicit) λ g → refl

    zero : high (1π' (suc n)) ≡ 1π' _
    zero = formula _ ∙ IsGroupHom.pres1 (snd E)

    scales : (z : fst R) → high (pos 2 ℤ[ R ]· z) ≡ pos 2 ℤ[ A ]· high z
    scales z = formula _ ∙ homPresℤ· E z (pos 2) ∙ cong (pos 2 ℤ[ A ]·_) (sym (formula z))

    doubles : (z : fst R) → pos 2 ℤ[ R ]· z ≡ 1π' _ → pos 2 ℤ[ A ]· high z ≡ 1π' _
    doubles z p = sym (scales z) ∙ cong high p ∙ zero

    reflects : (z : fst A) → pos 2 ℤ[ A ]· z ≡ 1π' _ → pos 2 ℤ[ R ]· low z ≡ 1π' _
    reflects z p = isoFunInjective a _ _ (scales (low z) ∙ cong (pos 2 ℤ[ A ]·_) (Iso.sec a z) ∙ p ∙ sym zero)

module At (h : James) (n : ℕ) where
  module A = Level₃ n (S₊∙ 7)
  module B = Level₃ n (S₊∙ 13)
  F = H h (suc (suc n))
  f = Ω→ (Ω→ h)
  L = π'∘∙Hom n f

  abstract
    compare : (x : fst A.R) → fst F (A.high x) ≡ B.high (fst L x)
    compare = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst (Target.up (suc (suc n)))) (cong (ST.map (h ∘∙_)) (retract g))
      ∙ cong ∣_∣₂ (sym (end (h ∘∙ up (up g))) ∙ cong up
        (sym (raise h (up g)) ∙ cong up (sym (raise (Ω→ h) g))))
      where
      retract : (g : A.x →∙ Ω (Ω (Ω (S₊∙ 7)))) →
        fst (Source.down (suc (suc n))) (A.high ∣ g ∣₂) ≡ ∣ up (up g) ∣₂
      retract g = cong (fst (Source.down (suc (suc n)))) (cong ∣_∣₂ (begin (up (up g))))
        ∙ Iso.ret (fst (Source.adj (suc (suc n)))) _
        where
        begin : (w : S₊∙ (suc (suc (suc n))) →∙ Ω (S₊∙ 7)) → up w ≡ Cubical.Homotopy.Group.SuspensionMap.botᵣ {A = S₊∙ 6} (suc (suc (suc n))) w
        begin w = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)
      end : (w : S₊∙ (suc (suc (suc n))) →∙ Ω (S₊∙ 13)) →
        up w ≡ Cubical.Homotopy.Group.SuspensionMap.botᵣ {A = S₊∙ 12} (suc (suc (suc n))) w
      end w = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

private
  abstract
    unit : (X : Pointed₀) → up (toSuspPointed X) ≡ idfun∙ _
    unit X = cong up (loop-ext (λ x → rUnit (fst (toSuspPointed X) x))) ∙ cancel (idfun∙ _)

    twice : up (up e) ≡ idfun∙ _
    twice = cong up (raise (toSuspPointed (S₊∙ 12)) (toSuspPointed (S₊∙ 11))
      ∙ cong (toSuspPointed (S₊∙ 12) ∘∙_) (unit (S₊∙ 11)) ∙ ∘∙-idˡ _) ∙ unit (S₊∙ 12)

abstract
  bottom : up (up (up triple)) ≡ idfun∙ _
  bottom = cong (λ z → up (up z)) (raise e (toSuspPointed (S₊∙ 10))
    ∙ cong (e ∘∙_) (unit (S₊∙ 10)) ∙ ∘∙-idˡ e) ∙ twice

  evaluate : (n : ℕ) (g : S₊∙ (suc n) →∙ S₊∙ 10) →
    Level₃.high n (S₊∙ 13) ∣ triple ∘∙ g ∣₂ ≡ ∣ s (s (s g)) ∣₂
  evaluate n g = cong ∣_∣₂ (Adjunction.natural 3 {Z = S₊∙ 13} triple g
    ∙ cong (_∘∙ s (s (s g))) bottom ∙ ∘∙-idʳ _)
