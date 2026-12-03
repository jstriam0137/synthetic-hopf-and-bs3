{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SquarefreeSlotIndices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask; emptyMask)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct using (Nonempty; isEmpty; empty-characterization)
open import HopfInvariantOne.Algebra.AdmissibleSimpleSystemFinite using (finite-mask)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Weights
import HopfInvariantOne.Algebra.FiniteWeightRows as Rows

module At (l : ℕ) where
  A = Nonempty l
  mask : Slot A → Mask l
  mask unit = emptyMask l
  mask (pos a) = a .fst
  private
    choose : (m : Mask l) (b : Bool) → isEmpty l m ≡ b → Slot A
    choose m true e = unit
    choose m false e = pos (m , e)
    empty-ok : ∀ n → isEmpty n (emptyMask n) ≡ true
    empty-ok zero = refl
    empty-ok (suc n) = empty-ok n
  slot : Mask l → Slot A
  slot m = choose m (isEmpty l m) refl
  private
    picks : (m : Mask l) (b : Bool) (e : isEmpty l m ≡ b) → slot m ≡ choose m b e
    picks m b e = J (λ b e → slot m ≡ choose m b e) refl e
    reads : (m : Mask l) (b : Bool) (e : isEmpty l m ≡ b) → mask (choose m b e) ≡ m
    reads m false e = refl
    reads m true e = sym (empty-characterization l m e)
  letter : Iso (Slot A) (Mask l)
  Iso.fun letter = mask
  Iso.inv letter = slot
  Iso.sec letter m = reads m (isEmpty l m) refl
  Iso.ret letter unit = picks (emptyMask l) true (empty-ok l)
  Iso.ret letter (pos a) = picks (a .fst) false (a .snd)
  to-row : ∀ {s} → V.Vec (Slot A) s → V.Vec (Mask l) s
  to-row V.[] = V.[]
  to-row (a V.∷ as) = mask a V.∷ to-row as
  from-row : ∀ {s} → V.Vec (Mask l) s → V.Vec (Slot A) s
  from-row V.[] = V.[]
  from-row (a V.∷ as) = slot a V.∷ from-row as
  rows : ∀ s → Iso (V.Vec (Slot A) s) (V.Vec (Mask l) s)
  Iso.fun (rows s) = to-row
  Iso.inv (rows s) = from-row
  Iso.sec (rows zero) V.[] = refl
  Iso.sec (rows (suc s)) (m V.∷ ms) = cong₂ V._∷_ (Iso.sec letter m) (Iso.sec (rows s) ms)
  Iso.ret (rows zero) V.[] = refl
  Iso.ret (rows (suc s)) (u V.∷ us) = cong₂ V._∷_ (Iso.ret letter u) (Iso.ret (rows s) us)
  module In (ks : V.Vec ℕ l) (d : ℕ) where
    module R = Rows.At (Mask l) (finite-mask l) (weight ks) using (Row; total)
    module W = Weights.At A (λ a → weight ks (a .fst)) Scalars d using (Index; Coeff; weight-of)
    private
      empty-weight : ∀ {n} (vs : V.Vec ℕ n) → weight vs (emptyMask n) ≡ 0
      empty-weight V.[] = refl
      empty-weight (v V.∷ vs) = empty-weight vs
    congruent : ∀ {s} (us : V.Vec (Slot A) s) → R.total (to-row us) ≡ W.weight-of us
    congruent V.[] = refl
    congruent (unit V.∷ us) = cong₂ _+_ (empty-weight ks) (congruent us)
    congruent (pos a V.∷ us) = cong (weight ks (a .fst) +_) (congruent us)
    index : (s : ℕ) → Iso (W.Index s) (R.Row s d)
    Iso.fun (index s) (us , e) = to-row us , congruent us ∙ e
    Iso.inv (index s) (ms , e) = from-row ms , sym (congruent (from-row ms)) ∙ cong R.total (Iso.sec (rows s) ms) ∙ e
    Iso.sec (index s) m = Σ≡Prop (λ _ → isSetℕ _ _) (Iso.sec (rows s) (m .fst))
    Iso.ret (index s) u = Σ≡Prop (λ _ → isSetℕ _ _) (Iso.ret (rows s) (u .fst))
    coordinates : (s : ℕ) → AbGroupEquiv (ΠAbGroup {X = R.Row s d} (λ _ → ℤ/2)) (W.Coeff s)
    coordinates s .fst = isoToEquiv (iso
      (λ f u → Bits.binary .fst .fst (f (Iso.fun (index s) u)))
      (λ f m → invEq (Bits.binary .fst) (f (Iso.inv (index s) m)))
      (λ f → funExt λ u → secEq (Bits.binary .fst) _ ∙ cong f (Iso.ret (index s) u))
      (λ f → funExt λ m → retEq (Bits.binary .fst) _ ∙ cong f (Iso.sec (index s) m)))
    coordinates s .snd = makeIsGroupHom λ f g → funExt λ u → Cubical.Algebra.Group.Morphisms.IsGroupHom.pres· (Bits.binary .snd) _ _
