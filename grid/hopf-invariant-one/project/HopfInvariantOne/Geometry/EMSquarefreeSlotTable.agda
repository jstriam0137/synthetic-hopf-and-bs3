{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMSquarefreeSlotTable where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _⊕_; and-assoc; ⊕-identityʳ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Maybe.Base using (nothing; just)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask; emptyMask)
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Masks
import HopfInvariantOne.Algebra.SquarefreeCoalgebraCoefficients as Q
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.ColoredCobarFaceHom as FH
import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap as Raw
import HopfInvariantOne.Algebra.SquarefreePartitionExpansion as Kr
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Geometry.EMSquarefreeExternalTerms as E
import HopfInvariantOne.Geometry.EMSquarefreeCoefficient as Co
import HopfInvariantOne.Geometry.SquarefreeSlotBranches as B
open Raw using (Slot; unit; pos)
open Q using (partition; equal)

private
  twice : (b : Bool) → b ⊕ b ≡ false
  twice false = refl
  twice true = refl
  gate : (z : Bool) → AbGroupHom Scalars Scalars
  gate z .fst a = a and z
  gate z .snd = makeIsGroupHom law
    where
    law : ∀ a b → (a ⊕ b) and z ≡ (a and z) ⊕ (b and z)
    law false false = refl
    law false true = refl
    law true false = sym (⊕-identityʳ z)
    law true true = sym (twice z)
  empty-test : (l : ℕ) (m : Mask l) → equal l m (emptyMask l) ≡ Masks.isEmpty l m
  empty-test zero tt = refl
  empty-test (suc l) (false , m) = empty-test l m
  empty-test (suc l) (true , m) = refl
  left-unit : (l : ℕ) (a m : Mask l) → partition l (emptyMask l) a m ≡ equal l a m
  right-unit : (l : ℕ) (a m : Mask l) → partition l a (emptyMask l) m ≡ equal l a m
  left-unit zero tt tt = refl
  left-unit (suc l) (false , a) (false , m) = left-unit l a m
  left-unit (suc l) (false , a) (true , m) = refl
  left-unit (suc l) (true , a) (false , m) = refl
  left-unit (suc l) (true , a) (true , m) = left-unit l a m
  right-unit zero tt tt = refl
  right-unit (suc l) (false , a) (false , m) = right-unit l a m
  right-unit (suc l) (false , a) (true , m) = refl
  right-unit (suc l) (true , a) (false , m) = refl
  right-unit (suc l) (true , a) (true , m) = right-unit l a m

module At (l : ℕ) where
  module T = Table.At l
  module Fh = FH.At T.A T.table Scalars twice
  module I = Fh.I
  module D = I.D
  module R = B.Rows l
  word : Slot T.A → Mask l
  word unit = emptyMask l
  word (pos a) = a .fst
  δ : ∀ {s} → R.Row s → V.Vec (Slot T.A) s → Bool
  δ V.[] V.[] = true
  δ (m V.∷ ms) (u V.∷ us) = equal l (word u) m and δ ms us
  private
    endpoint : (u : Slot T.A) (b : Bool) → equal l (word u) (emptyMask l) and b ≡ D.endpoint u b
    endpoint unit b = cong (_and b) (Q.equal-self l (emptyMask l))
    endpoint (pos a) b = cong (_and b) (empty-test l (a .fst) ∙ a .snd)
    product : (u v : Slot T.A) (m : Mask l) (b : Bool) → D.product u v (λ w → equal l (word w) m and b)
      ≡ partition l (word u) (word v) m and b
    product unit v m b = cong (_and b) (sym (left-unit l (word v) m))
    product (pos a) unit m b = cong (_and b) (sym (right-unit l (a .fst) m))
    product (pos a) (pos b) m tail = cases (T.F.combine a b) refl
      where
      module K = Q.Actual l
      cases : (c : Cubical.Data.Maybe.Base.Maybe T.A) (e : T.F.combine a b ≡ c) →
        D.total (λ t → equal l (t .fst) m and tail) (Table.entries c) ≡ partition l (a .fst) (b .fst) m and tail
      cases nothing e = cong (_and tail) (sym (IsGroupHom.pres1 (K.coefficient m .snd))
        ∙ cong (K.coefficient m .fst) (sym (T.F.combine-value a b ∙ cong T.F.coefficient e)) ∙ K.multiplication-matrix (a .fst) (b .fst) m)
      cases (just h) e = ⊕-identityʳ _ ∙ cong (_and tail) (sym (K.on-monomial m (h .fst))
        ∙ cong (K.coefficient m .fst) (sym (T.F.combine-value a b ∙ cong T.F.coefficient e)) ∙ K.multiplication-matrix (a .fst) (b .fst) m)
    partitions : (m a b : Mask l) (t : Bool) →
      C.sum m Scalars (λ h → equal l a (E.masks m h .fst) and (equal l b (E.masks m h .snd) and t)) ≡ partition l a b m and t
    partitions m a b t = cong (C.sum m Scalars) (funExt λ h → and-assoc _ _ _)
      ∙ sym (C.sum-hom m (gate t) (λ h → equal l a (E.masks m h .fst) and equal l b (E.masks m h .snd)))
      ∙ cong (_and t) (Co.fold l m (λ x y → equal l a x and equal l b y) ∙ Kr.Kronecker.coefficient l a b m)
    zero-sum : {l' : ℕ} (m : Mask l') → C.sum m Scalars (λ _ → false) ≡ false
    zero-sum {zero} tt = refl
    zero-sum {suc h} (false , m) = zero-sum m
    zero-sum {suc h} (true , m) = cong₂ _⊕_ (zero-sum m) (zero-sum m)
    hom-row : ∀ {s} (i : F.Fin (suc (suc s))) (ms : R.Row s) (b : Bool) (f : R.Branch i ms → Bool) →
      R.sum i ms Scalars (λ t → b and f t) ≡ b and R.sum i ms Scalars f
    hom-row i ms true f = refl
    hom-row F.zero ms false f = refl
    hom-row (F.suc i) V.[] false f = refl
    hom-row (F.suc F.zero) (m V.∷ ms) false f = zero-sum m
    hom-row (F.suc (F.suc i)) (m V.∷ ms) false f = hom-row (F.suc i) ms false f
    face-scale : ∀ {s} (i : F.Fin (suc (suc s))) (h : Fh.T s .fst) (b : Bool) us →
      b and I.face i h us ≡ I.face i (λ v → b and h v) us
    face-scale i h true us = refl
    face-scale i h false us = sym (funExt⁻ (IsGroupHom.pres1 (Fh.face i .snd)) us)
  coefficient : ∀ {s} (i : F.Fin (suc (suc s))) (ms : R.Row s) (us : V.Vec (Slot T.A) (suc s)) →
    R.sum i ms Scalars (λ t → δ (R.output i ms t) us) ≡ I.face i (δ ms) us
  coefficient F.zero ms (u V.∷ us) = endpoint u (δ ms us)
  coefficient (F.suc F.zero) V.[] (u V.∷ V.[]) = endpoint u true
  coefficient (F.suc F.zero) (m V.∷ ms) (u V.∷ v V.∷ us) = partitions m (word u) (word v) (δ ms us) ∙ sym (product u v m (δ ms us))
  coefficient (F.suc (F.suc i)) (m V.∷ ms) (u V.∷ v V.∷ us) = hom-row (F.suc i) ms bit (λ t → δ (R.output (F.suc i) ms t) (v V.∷ us))
    ∙ cong (bit and_) (coefficient (F.suc i) ms (v V.∷ us)) ∙ face-scale (F.suc i) (δ ms) bit (v V.∷ us)
    where bit = equal l (word u) m
