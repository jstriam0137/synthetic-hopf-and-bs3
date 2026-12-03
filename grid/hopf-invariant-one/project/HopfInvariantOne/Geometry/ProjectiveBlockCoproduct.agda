{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Geometry.ProjectiveBlockInput as Input
import HopfInvariantOne.Geometry.ProjectiveBlockExpansion as Expand
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C

module At (Y : Type₀) (n : ℕ) (u : coHom n ℤ/2 Y) (b : ℕ) where
  module Iu = Input.At Y n u using (pull; graded; unit; product; splits; module Single; module P)
  module P = Expand.Product Iu.P.X using (native; tagged)
  module E = Expand.At Y b using (module L; module G; module P; module A; module Rte; module Bp; module Reading; Split; local)
  module S = C.At n using (primitive-family; module S)
  single : ∀ {l} (ks : V.Vec ℕ l) → S.S.family ks → E.L.family ks
  single V.[] v = tt
  single (k V.∷ ks) v = Iu.Single.pull u k .fst (v .fst) , single ks (v .snd)
  combined : ∀ {l} (ks : V.Vec ℕ l) → S.S.family ks → E.G.family ks
  combined V.[] v = tt
  combined (k V.∷ ks) v = Iu.pull b k .fst (v .fst) , combined ks (v .snd)
  splits : ∀ {l} (ks : V.Vec ℕ l) (v : S.S.family ks) → S.primitive-family ks v → E.Split ks (combined ks v) (single ks v)
  splits V.[] v p = tt
  splits (k V.∷ ks) v p = Iu.splits b (k , v .fst) (p .fst) , splits ks (v .snd) (p .snd)
  natural : ∀ {l} (ks : V.Vec ℕ l) (v : S.S.family ks) (m : Mask l) →
    Iu.graded b (P.tagged ks v m) ≡ E.P.tagged ks (combined ks v) m
  natural V.[] v tt = Iu.unit b
  natural (k V.∷ ks) v (false , m) = natural ks (v .snd) m
  natural (k V.∷ ks) v (true , m) = Iu.product b (k , v .fst) (P.tagged ks (v .snd) m)
    ∙ cong (E.A.raw (Iu.graded b (k , v .fst))) (natural ks (v .snd) m)
  module Read (Vg : AbGroup ℓ-zero) where
    module R = E.Reading Vg using (module H; expansion)
    coefficient : (ρ : R.H.Coordinates) {l : ℕ} (ks : V.Vec ℕ l)
      (v : S.S.family ks) (p : S.primitive-family ks v) (m : Mask l) →
      ρ (weight ks m) .fst (Iu.pull b (weight ks m) .fst (S.S.product ks v m))
      ≡ E.Rte.fold m Vg (λ r → R.H.read ρ (E.Bp.external b (E.local ks (single ks v) m r)))
    coefficient ρ ks v p m = cong (R.H.read ρ)
      (cong (Iu.graded b) (P.native ks v m) ∙ natural ks v m)
      ∙ R.expansion ρ ks (combined ks v) (single ks v) (splits ks v p) m
