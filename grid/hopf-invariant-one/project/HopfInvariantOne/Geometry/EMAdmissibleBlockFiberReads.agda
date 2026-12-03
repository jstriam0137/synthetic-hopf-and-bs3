{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.EMAdmissibleBlockFiberReads where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (false)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as Slots
import HopfInvariantOne.Geometry.EMAdmissiblePrimitiveCoordinates as Coordinates
import HopfInvariantOne.Geometry.ProjectiveBlockFibers as Fibers
import HopfInvariantOne.Geometry.ProjectiveBlockCoproduct as Coproduct
import HopfInvariantOne.Geometry.ProjectivePrimitiveWordMatrix as Primitive
import HopfInvariantOne.Geometry.ProjectiveMaskInput as MaskInput
import HopfInvariantOne.Geometry.TaggedExternalRead as T
import HopfInvariantOne.Serre.BorelEMMonomialValues as Mon

module At (k D b : ℕ) where
  module C = Coordinates.At k D using (Label; B; X; projective; pull; value; zero-degree; singleton)
  Y = C.X
  private module W = Primitive.At k using (module I)
  module A = MaskInput.At k D using (module H; module L; ks; values; letter)
  module P = Coproduct.At Y (suc k) W.I.class b using (single; module S)
  module G = Fibers.At Y b using (vacant; singleton; module L; module B; module R)
  l = A.H.Fd.count
  V₀ = P.single A.ks A.values
  local = G.B.local A.ks V₀
  module K = Slots.At l using (Slot; match)
  private
    image : T.Class C.B → T.Class Y
    image (d , v) = d , C.pull d .fst v
    leaf : ∀ {c} (ks : V.Vec ℕ c) (vs : P.S.S.family ks) (i : F.Fin c) →
      G.L.leaf ks (P.single ks vs) i ≡ image (A.L.leaf ks vs i)
    leaf (d V.∷ ks) vs F.zero = refl
    leaf (d V.∷ ks) vs (F.suc i) = leaf ks (vs .snd) i
  vacant : (m : Mask l) (r : G.R.Route m) (i : F.Fin b) (h : C.Label)
    → ((x : K.Slot m) → G.R.assign m r x ≡ i → Empty.⊥)
    → T.read Y (C.projective h) (local m r i) ≡ false
  vacant m r i h ne = cong (T.read Y (C.projective h)) (G.vacant A.ks V₀ m r i ne) ∙ C.zero-degree h (Mon.At.P.one Y .snd)
  singleton : (m : Mask l) (r : G.R.Route m) (x : K.Slot m) (h : C.Label)
    → ((y : K.Slot m) → G.R.assign m r y ≡ G.R.assign m r x → y ≡ x)
    → T.read Y (C.projective h) (local m r (G.R.assign m r x)) ≡ K.match (x .fst) h
  singleton m r x h only = cong (T.read Y (C.projective h))
    (G.singleton A.ks V₀ m r x only ∙ leaf A.ks A.values (x .fst) ∙ cong image (A.letter (x .fst)))
    ∙ C.singleton (x .fst) h
