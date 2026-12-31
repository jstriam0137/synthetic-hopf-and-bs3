{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicKernelCoordinates where

-- A pair of order-eight classes need not desuspend themselves.
-- Desuspending their doubles and retaining one last involution
-- suffices if the long cyclic Hopf class is available.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (both; period)
open import ChosenCharts using (C; _⊕_)
open import DyadicPowers using (dyadic)
open import EighteenTwelveCoordinates using (Model)
import CyclicKernelAdjustment
import EighteenTwelveCoordinates
import DyadicSummand
open IsGroupHom

K = C 8 ⊕ C 8 ⊕ C 2
private
  abstract
    small : (u : fst K) → Period 8 K u
    small = both {C 8} {C 8 ⊕ C 2} 8 (period 7 1)
      (both {C 8} {C 2} 8 (period 7 1) (period 1 4))

    not-four : ¬ Period 4 (C 8) fone
    not-four t = znots (sym (cong fst t))

module At {G B Z L : Group₀} (c : Comm G) (d : Comm B) (E : GroupHom G B) (H : GroupHom G Z)
  (joint : (u : fst G) → isInKer E u → isInKer H u → Period 2 G u)
  (m : fst G) (zero : isInKer H m)
  (cases : (u : fst G) → isInKer E u → Period 2 G u →
    T.∥ (u ≡ GroupStr.1g (snd G)) ⊎ (u ≡ m) ∥₁)
  (descend : (a : fst B) → T.∥ Σ[ u ∈ fst G ] isInKer H u × (fst E u ≡ pos 2 ℤ[ B ]· a) ∥₁)
  (odd : (k : ℕ) (y : fst L) → dyadic L k y ≡ GroupStr.1g (snd L) → y ≡ GroupStr.1g (snd L))
  (e : GroupEquiv (K ⊕ L) B)
  (r : GroupHom B (C 2)) (w : fst G) (tw : Period 2 G w) (last : ¬ isInKer r (fst E w))
  (x : fst G) (k : ℕ) (tx : Period (2 ^ k) G x)
  (length : Period 16 Z (fst H x)) (long : ¬ Period 8 Z (fst H x)) where
  private
    module R = DyadicSummand.At {K} {L} 3 d small odd e
    module X = CyclicKernelAdjustment.At c E H joint m zero cases x
      (R.reduce k _ (send {n = 2 ^ k} E x tx)) length long
    put : GroupHom K B
    put = compGroupHom ((λ y → y , GroupStr.1g (snd L)) , makeIsGroupHom (λ _ _ → cong (_ ,_) (sym (GroupStr.·IdR (snd L) _)))) (GroupEquiv→GroupHom e)
    inv = invGroupEquiv e
    p q : GroupHom B (C 8)
    p = compGroupHom (GroupEquiv→GroupHom inv) (fst ∘ fst , makeIsGroupHom (λ _ _ → refl))
    q = compGroupHom (GroupEquiv→GroupHom inv) (fst ∘ snd ∘ fst , makeIsGroupHom (λ _ _ → refl))
    a b : fst B
    a = fst put (fone , fzero , fzero)
    b = fst put (fzero , fone , fzero)

    abstract
      at : (y : fst K) → T.∥ X.Adjusted (fst put y) ∥₁
      at y = T.rec T.squash₁ (λ { (v , t , l) → X.adjust _
        (send {n = 8} put y (small y)) v t l }) (descend (fst put y))

      hit : (i : GroupHom B (C 8)) (v : fst B) (s : X.Adjusted v) (j : fst (C 8)) →
        fst i v ≡ j → fst i (fst E (pos 2 ℤ[ G ]· fst s)) ≡ pos 4 ℤ[ C 8 ]· j
      hit i v s j h = cong (fst i) (snd (snd s)) ∙ homPresℤ· i v (pos 4)
        ∙ cong (pos 4 ℤ[ C 8 ]·_) h

      left : fst p a ≡ fone
      left = cong (fst ∘ fst) (retEq (fst e) ((fone , fzero , fzero) , GroupStr.1g (snd L)))

      right : fst q b ≡ fone
      right = cong (fst ∘ snd ∘ fst) (retEq (fst e) ((fzero , fone , fzero) , GroupStr.1g (snd L)))

      off : fst q a ≡ fzero
      off = cong (fst ∘ snd ∘ fst) (retEq (fst e) ((fone , fzero , fzero) , GroupStr.1g (snd L)))

  module With (s : X.Adjusted a) (t : X.Adjusted b) where
    module U = EighteenTwelveCoordinates.At c E p q r x (fst s) (fst t) w X.order
      (fst (snd s)) (fst (snd t)) tw X.exact X.short₁₆
      (λ h → not-four (sym (hit p a s fone left) ∙ h))
      (λ h → not-four (sym (hit q b t fone right) ∙ h)) (hit q a s fzero off) last

  abstract
    chart : Bound 1024 (fst (Torsion.group G c 32)) → T.∥ GroupEquiv Model (Torsion.group G c 32) ∥₁
    chart bound = T.map2 (λ s t → With.U.chart s t bound) (at (fone , fzero , fzero)) (at (fzero , fone , fzero))

    chosen : ((a : fst B) → Σ[ u ∈ fst G ] isInKer H u × (fst E u ≡ pos 2 ℤ[ B ]· a)) →
      Bound 1024 (fst (Torsion.group G c 32)) → GroupEquiv Model (Torsion.group G c 32)
    chosen choose-preimage bound = With.U.chart (choose (fone , fzero , fzero)) (choose (fzero , fone , fzero)) bound
      where
      choose : (y : fst K) → X.Adjusted (fst put y)
      choose y = let v , t , l = choose-preimage (fst put y) in X.select _
        (send {n = 8} put y (small y)) v t l

    long-axis : (choose-preimage : (a : fst B) →
        Σ[ u ∈ fst G ] isInKer H u × (fst E u ≡ pos 2 ℤ[ B ]· a))
      (bound : Bound 1024 (fst (Torsion.group G c 32))) →
      fst (fst (fst (chosen choose-preimage bound)) (fzero , fzero , fzero , fone)) ≡ x
    long-axis choose-preimage bound =
      A.·IdL _ ∙ A.·IdL _ ∙ A.·IdL _ ∙ A.·IdR _
      where module A = GroupStr (snd G)
