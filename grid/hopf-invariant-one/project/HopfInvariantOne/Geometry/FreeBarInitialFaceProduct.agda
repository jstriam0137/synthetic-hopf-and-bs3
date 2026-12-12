{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarInitialFaceProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.TensorProduct
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Raw
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Basis
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Faces
import HopfInvariantOne.Geometry.ActualOperationBarChains as Ch
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as Prefix
import HopfInvariantOne.Geometry.FreeBarMergedSlotValue as Value
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Stable

module At (range : G.Cutoffs) where
  private module W = Faces.In range using (actual; axes)
  private
    native : (n : ℕ) (q : Faces.Profile n) (l : Basis.Labels (G.In.slots range n q)) →
      W.actual n q (W.axes n q l) ≡ Basis.words (G.In.slots range n q) l
    native zero q tt = refl
    native (suc n) q (b , l) = cong ((b .fst , b .snd .snd) ,_) (native n (λ j → q (F.suc j)) l)
  module In (s t a : ℕ) (θ : BasisWord (suc a)) where
    private
      e = suc a
      r = e + t
      module B where
        open G.In.At range (suc s) t public using (lists)
        module P = G.In.At.P range (suc s) t using (Profile)
        module Sum = G.In.At.Sum range (suc s) t using (basis)
      module T where
        module Sum = G.In.At.Sum range (suc s) r using (basis)
      module P = Prefix.At.Prefix.In range a θ (suc s) t using (profile; prefix)
      module C = Ch.At range (suc s) r using (face; module Face)
    module Cell (q : B.P.Profile) where
      private
        f = suc (q .fst F.zero)
        module Face = C.Face F.zero (P.profile q) using (module C; on-words)
      p = Face.C.q
      σ = G.In.slot range (p .fst F.zero)
      tail = G.In.slots range s (λ j → q .fst (F.suc j))
      module M = Value.At σ f e (+-comm f e) using (coefficient; identifies)
      private module S = Stable.InWindow (Bar.Slot.k σ) (suc (Bar.Slot.d σ)) (Bar.Slot.window σ) using (equivalence)
      computes : (b : BasisWord f) (l : Basis.Labels tail) →
        C.face F.zero .fst (P.prefix .fst (B.Sum.basis q .fst (Basis.axis (B.lists q) (b , l)))) ≡
        T.Sum.basis p .fst (S.equivalence .fst .fst (M.coefficient θ b) ⊗ Basis.axis tail l)
      computes b l = Face.on-words (θ , b , l) ∙ cong (T.Sum.basis p .fst) (cong₂ (_⊗_ {AGr = Bar.Slot.R.H σ} {BGr = Bar.Bar tail})
        (M.identifies θ b (merged F.zero .snd)) (cong (λ u → Bar.pure tail (Raw.input tail u)) (native s (λ j → q .fst (F.suc j)) l)))
        where
        merged : Faces.Tuple (suc s) (p .fst)
        merged = Faces.compose F.zero (P.profile q .fst) (W.axes (suc (suc s)) (P.profile q .fst) (θ , b , l))
