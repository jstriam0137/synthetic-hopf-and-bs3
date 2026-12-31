{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoStepKernelCoordinates where

-- Double suspension has a cyclic kernel and contains all doubles.
-- Test the fourth multiples of two chosen lifts, up to truncation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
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
open import TwoStepKernelBases using (Long; Flat)
import TwoStepKernelBases as Bases
import DyadicSummand
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

K = C 8 ⊕ C 8 ⊕ C 2
private
  abstract
    small : (u : fst K) → Period 8 K u
    small = both {C 8} {C 8 ⊕ C 2} 8 (period 7 1)
      (both {C 8} {C 2} 8 (period 7 1) (period 1 4))

    not-four : ¬ Period 4 (C 8) fone
    not-four t = znots (sym (cong fst t))

module At {G B L : Group₀} (c : Comm G) (E : GroupHom G B)
    (r : GroupHom B (C 2)) (w : fst G) (tw : Period 2 G w) (last : ¬ isInKer r (fst E w))
    (m : fst G) (tm : Period 2 G m) (live : ¬ (m ≡ GroupStr.1g (snd G))) (dead : isInKer E m)
    (cases : (u : fst G) → isInKer E u → T.∥ (u ≡ GroupStr.1g (snd G)) ⊎ (u ≡ m) ∥₁)
    (descend : (a : fst B) → isInIm E (pos 2 ℤ[ B ]· a))
    (bound : Bound 64 (fst (Torsion.group G c 8)))
    (e : GroupEquiv (K ⊕ L) B) where
  private
    module A = Bases.At {Z = C 8} c E r w tw last m tm live dead bound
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
      four : (j : fst K) (u : fst G) → fst E u ≡ pos 2 ℤ[ B ]· fst put j →
        T.∥ Period 4 G u ⊎ (pos 4 ℤ[ G ]· u ≡ m) ∥₁
      four j u t = cases _ (homPresℤ· E u (pos 4) ∙ cong (pos 4 ℤ[ B ]·_) t
        ∙ sym (multiply B (fst put j) 4 2) ∙ send {n = 8} put j (small j))

      hit : (i : GroupHom B (C 8)) (v : fst B) (u : fst G)
        (t : fst E u ≡ pos 2 ℤ[ B ]· v) (j : fst (C 8)) →
        fst i v ≡ j → fst i (fst E (pos 2 ℤ[ G ]· u)) ≡ pos 4 ℤ[ C 8 ]· j
      hit i v u t j h = cong (fst i) (homPresℤ· E u (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) t
        ∙ sym (multiply B v 2 2)) ∙ homPresℤ· i v (pos 4) ∙ cong (pos 4 ℤ[ C 8 ]·_) h

      left : fst p a ≡ fone
      left = cong (fst ∘ fst) (retEq (fst e) ((fone , fzero , fzero) , GroupStr.1g (snd L)))

      right : fst q b ≡ fone
      right = cong (fst ∘ snd ∘ fst) (retEq (fst e) ((fzero , fone , fzero) , GroupStr.1g (snd L)))

      off : fst q a ≡ fzero
      off = cong (fst ∘ snd ∘ fst) (retEq (fst e) ((fone , fzero , fzero) , GroupStr.1g (snd L)))

  module With (u v : fst G) (i : fst E u ≡ pos 2 ℤ[ B ]· a) (j : fst E v ≡ pos 2 ℤ[ B ]· b) where
    private
      module U = A.Pair p q u v (λ h → not-four (sym (hit p a u i fone left) ∙ h))
        (λ h → not-four (sym (hit q b v j fone right) ∙ h)) (hit q a u i fzero off)
    chart : T.∥ A.Choice ∥₁
    chart = T.map2 U.choose (four (fone , fzero , fzero) u i) (four (fzero , fone , fzero) v j)

  abstract
    chart : T.∥ A.Choice ∥₁
    chart = T.rec2 T.squash₁ (λ { (u , i) (v , j) → With.chart u v i j })
      (descend a) (descend b)

    flat : ((u : fst G) → ¬ (pos 4 ℤ[ G ]· u ≡ m)) →
      T.∥ GroupEquiv Flat (Torsion.group G c 8) ∥₁
    flat avoid = T.rec2 T.squash₁ (λ { (u , i) (v , j) →
      T.map2 (λ r s → A.Short.chart p q u v (short u r) (short v s)
        (λ h → not-four (sym (hit p a u i fone left) ∙ h))
        (λ h → not-four (sym (hit q b v j fone right) ∙ h)) (hit q a u i fzero off))
        (four (fone , fzero , fzero) u i) (four (fzero , fone , fzero) v j) })
      (descend a) (descend b)
      where
      short : (u : fst G) → Period 4 G u ⊎ (pos 4 ℤ[ G ]· u ≡ m) → Period 4 G u
      short u (inl t) = t
      short u (inr t) = Empty.rec (avoid u t)
