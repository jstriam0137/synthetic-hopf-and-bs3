{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimitiveBinaryCountWeights where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Properties using (+-assoc; +-comm; +-zero)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit.Base using (tt)
import Cubical.Data.Vec.Base as Vec
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (Dec; yes; no)
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable as Table
import HopfInvariantOne.Algebra.PrimitiveBinaryCobarBarFaces as Faces
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Masks
import HopfInvariantOne.Algebra.ExteriorPrimitiveFunctionals as P
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Aug
import HopfInvariantOne.Algebra.ExteriorWordCounts as Counts
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.ColoredCobarWeight as Weight
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

dot : ∀ {n} → Vec.Vec ℕ n → E.Index n → ℕ
dot Vec.[] tt = 0
dot (k Vec.∷ ks) (a , as) = a · k + dot ks as

private
  zero-mask : ∀ {n} (ks : Vec.Vec ℕ n) → Table.weight ks (Masks.emptyMask n) ≡ 0
  zero-mask Vec.[] = refl
  zero-mask (k Vec.∷ ks) = zero-mask ks

  atom-weight : ∀ {n} (ks : Vec.Vec ℕ n) (i : Fin.Fin n) → Table.weight ks (P.atom n i .fst) ≡ Vec.lookup i ks
  atom-weight (k Vec.∷ ks) Fin.zero = cong (k +_) (zero-mask ks) ∙ +-zero k
  atom-weight (k Vec.∷ ks) (Fin.suc i) = atom-weight ks i

  dot-zero : ∀ {n} (ks : Vec.Vec ℕ n) → dot ks (Aug.zero-index n) ≡ 0
  dot-zero Vec.[] = refl
  dot-zero (k Vec.∷ ks) = dot-zero ks

  dot-inc : ∀ {n} (ks : Vec.Vec ℕ n) (i : Fin.Fin n) a → dot ks (Counts.increment n i a) ≡ Vec.lookup i ks + dot ks a
  dot-inc (k Vec.∷ ks) Fin.zero (a , as) = sym (+-assoc k (a · k) (dot ks as))
  dot-inc (k Vec.∷ ks) (Fin.suc i) (a , as) = cong (a · k +_) (dot-inc ks i as)
    ∙ +-assoc (a · k) (Vec.lookup i ks) (dot ks as)
    ∙ cong (_+ dot ks as) (+-comm (a · k) (Vec.lookup i ks))
    ∙ sym (+-assoc (Vec.lookup i ks) (a · k) (dot ks as))

module FaceData (n : ℕ) where
  open Faces.At n public using (twice; unpack; pack; unpack-pack)
  module T = Faces.At.T n using (A; table; homogeneous)
  module Q = Faces.At.Q n using (N)
  module B where
    module At (r : ℕ) = Faces.At.B.At n r using (basis)
  module Level (r : ℕ) where
    open Faces.At.Level n r public using (coordinates)
    module K = Faces.At.Level.K n r using (basis-off-diagonal)

module WordData (n : ℕ) where
  open Counts.Construction n public using (count)
  module W = Counts.Construction.W n using (Word; factors)

module At (n : ℕ) (ks : Vec.Vec ℕ n) where
  module F = FaceData n
  module T = F.T
  module B = F.B
  module C = WordData n
  module W = Weight.At T.A (λ a → Table.weight ks (a .fst)) T.table (T.homogeneous ks) AC.Scalars F.twice using (wt; gate; gate-zero)

  word-weight : ∀ r (w : C.W.Word r) → W.wt (F.unpack r (C.W.factors r w)) ≡ dot ks (C.count r w)
  word-weight zero tt = sym (dot-zero ks)
  word-weight (suc r) (i , w) = cong₂ _+_ (atom-weight ks i) (word-weight r w)
    ∙ sym (dot-inc ks i (C.count r w))

  atomic : ∀ r → C.W.Word r → F.Q.N r
  atomic r w = F.Level.coordinates r .fst .fst (B.At.basis r (C.W.factors r w) .fst true)

  -- Every atomic generator of the count-vector basis lies in exactly
  -- its weighted-count summand, already at the cochain level.
  select-atomic : ∀ r (s : ℕ → Bool) (w : C.W.Word r) as
    → W.gate (s (W.wt as)) (atomic r w as) ≡ W.gate (s (dot ks (C.count r w))) (atomic r w as)
  select-atomic r s w as = cases (Indices.Construction.normal-discrete n r (C.W.factors r w) (F.pack as))
    where
    cases : Dec (C.W.factors r w ≡ F.pack as) → W.gate (s (W.wt as)) (atomic r w as) ≡ W.gate (s (dot ks (C.count r w))) (atomic r w as)
    cases (yes p) = cong (λ t → W.gate (s t) (atomic r w as))
      (cong W.wt (sym (F.unpack-pack as) ∙ cong (F.unpack r) (sym p)) ∙ word-weight r w)
    cases (no different) = cong (W.gate (s (W.wt as))) zero-at ∙ W.gate-zero (s (W.wt as))
      ∙ sym (W.gate-zero (s (dot ks (C.count r w)))) ∙ sym (cong (W.gate (s (dot ks (C.count r w)))) zero-at)
      where
      zero-at = F.Level.K.basis-off-diagonal r (C.W.factors r w) (F.pack as) different true
