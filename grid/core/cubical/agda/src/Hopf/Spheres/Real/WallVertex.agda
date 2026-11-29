{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Real.WallVertex where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List using (List; _∷_; length)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Susp.Base using (Susp; north; south)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart)
import Hopf.Geometry.WallSectionPoles17 as Poles
import Hopf.Cochains.BoundedVertex as Vertex

pole : ∀ {ℓ} {A : Type ℓ} → Bool → Susp A
pole true = north
pole false = south

module Construction {ℓ : Level} (Cell : Type ℓ) (pr le : Cell → Cell → Type ℓ)
  (weak : {p q : Cell} → pr p q → le p q) (ident : (p : Cell) → le p p)
  (rank : Cell → ℕ) where
  module Q = Poles.Construction Cell pr le weak ident rank
  module W = Q.W
  module C = Q.C
  module V = Vertex.Construction Cell pr le weak rank

  module At (p : Cell) (rank0 : rank p ≡ 0) (X : Type ℓ) where
    cert : (U : W.Region) → W.holds U p → C.Certificate (W.holds U) p
    cert U mem q h = W.down U h mem

    module E (U : W.Region) (mem : W.holds U p) =
      V.At (W.holds U) p rank0 (cert U mem) X

    sample : (U : W.Region) → W.holds U p → C.Cochain17 (W.holds U) X → X
    sample U mem = E.evaluate17 U mem

    abstract
      useMembership : (U : W.Region) (w : C.Certificate (W.holds U) p)
        (v : W.holds U p) (s : C.Cochain17 (W.holds U) X) →
        V.At.evaluate17 (W.holds U) p rank0 w X s ≡ sample U v s
      useMembership U w v s = cong
        (λ t → V.At.evaluate17 (W.holds U) p rank0 t X s)
        (funExt λ q → funExt λ h → W.prop U q (w q h) (cert U v q h))

    abstract
      restriction : (U V : W.Region) (j : W.Inclusion U V)
        (u : W.holds U p) (v : W.holds V p) (s : C.Cochain17 (W.holds V) X) →
        sample U u (C.res17 j s) ≡ sample V v s
      restriction U V j u v s = cong
        (λ w → Vertex.Construction.At.evaluate17 Cell pr le weak rank (W.holds V) p rank0 w X s)
        (funExt λ q → funExt λ h → W.prop V q (j q (cert U u q h)) (cert V v q h))

    module Chart (ambient : W.Region) (P : Type ℓ) (rho : P → C.Cochain17 (W.holds ambient) X) where
      module S = Q.Target X ambient P rho
      module Co = S.Coeff

      signed : W.FacetPair → Bool → W.Region
      signed f true = W.positive f
      signed f false = W.negative f

      capInto : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (s : Bool) →
        W.Inclusion (W.clip b (signed f s)) (W.walls (f ∷ fs) b)
      capInto f fs b true = S.positiveCapInto f fs b
      capInto f fs b false = W.rightIn (W.negative-cover fs b f)

      abstract
        signedCap : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
          (ready : W.AllClips Co.CoefficientRoom (f ∷ fs) b) (s : Bool)
          (g : Susp (WallSphere (length fs)) → P) →
          C.res17 (capInto f fs b s) (equivFun (chart (Co.wallModel (f ∷ fs) b j ready)) g)
            ≡ C.res17 (λ q h → j q (fst h)) (rho (g (pole s)))
        signedCap f fs b j ready true g = S.capObservation f fs b j ready g
        signedCap f fs b j (W.clips-step hb hp hn) false g =
          cong (C.res17 (W.rightIn (W.negative-cover fs b f)))
            (cong (λ e → equivFun e g) Step.modelStep) ∙ Step.Pole.rightObservation g
          where module Step = S.Step f fs b j hb hp hn

        atCap : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
          (ready : W.AllClips Co.CoefficientRoom (f ∷ fs) b) (s : Bool)
          (w : W.holds (W.walls (f ∷ fs) b) p) (c : W.holds (W.clip b (signed f s)) p)
          (v : W.holds ambient p) (g : Susp (WallSphere (length fs)) → P) →
          sample (W.walls (f ∷ fs) b) w (equivFun (chart (Co.wallModel (f ∷ fs) b j ready)) g)
          ≡ sample ambient v (rho (g (pole s)))
        atCap f fs b j ready s w c v g =
          sym (restriction cap (W.walls (f ∷ fs) b) (capInto f fs b s) c w _)
          ∙ cong (sample cap c) (signedCap f fs b j ready s g)
          ∙ restriction cap ambient (λ q h → j q (fst h)) c v _
          where
          cap : W.Region
          cap = W.clip b (signed f s)
