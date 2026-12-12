{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Extension.Finish8 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductivePathEndpointCast as Endpoint
import Hopf.Carriers.Boundary.Evaluation.PureUnit8 as PureUnit
import Hopf.Carriers.Boundary.Extension.LayerPath8 as Layers
import Hopf.Carriers.Boundary.Extension.Seed8 as Seed

module Construction {ℓ : Level} (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q) (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where
  module B = Seed.Construction C pr le weak rank ident T propT inside X using (module S; module E; module P; Selection; drop; module Solid)
  open B using (module S; module P; Selection; drop)
  module L = Layers.Construction C pr le weak rank using (module At)
  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module H = B.Solid solid using (module Reading; reader; restriction)
    module Molecule = PureUnit.Construction.Solid C pr le weak rank ident T propT inside X solid using (module At)
    module At (U V : S.Region) (pair : P.TotalProgram8 U V)
      (inc : (p : C) → U p → V p) (faces : Selection U) (propV : (p : C) → isProp (V p)) where
      module R = H.Reading U V pair inc faces propV using (lowerReadback; module At)
      module G = L.At X (S.Cochain9 V X) (S.const9 V {X = X}) U using (Full; trim; Site; site; layerPath)
      first last : G.Full
      first = H.reader U V pair faces
      last = H.restriction U V inc
      lower : G.trim first ≡ G.trim last
      lower = R.lowerReadback
      module Cell (p : C) (r : rank p ≡ 7) (u : S.Certificate U p) where
        module Local = R.At.Local p r u using (nativeOperator)
        module Args = Molecule.At U V pair p r u using (localArgument)
        front : G.Site (lower i0) p u
        front = (λ s → fst (Local.nativeOperator r) (Args.localArgument s)) , snd (Local.nativeOperator r)
        back : G.Site (lower i1) p u
        back = (λ s → S.layer8 (drop s) p r (λ q h → inc q (u q h))) , (λ x → refl)
        abstract
          frontChart : Id.Identity {A = G.Site (lower i0) p u} front (G.site first p r u)
          frontChart = Id.identity
          backChart : Id.Identity {A = G.Site (lower i1) p u} back (G.site last p r u)
          backChart = Id.identity
        Line = PathP (λ i → G.Site (lower i) p u) front back
        align : Line → PathP (λ i → G.Site (lower i) p u) (G.site first p r u) (G.site last p r u)
        align = Endpoint.cast {A = λ i → G.Site (lower i) p u} frontChart backChart
      abstract
        finish : ((p : C) (r : rank p ≡ 7) (u : S.Certificate U p) → Cell.Line p r u) → first ≡ last
        finish op = G.layerPath first last lower (λ p r u → Cell.align p r u (op p r u))
