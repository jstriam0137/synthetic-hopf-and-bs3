{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleUnitFiltration where

-- Stop the circle filtration at any incidence d ≥ 3. If all preceding
-- incidences act invertibly on p-torsion, the d-th pair alone computes
-- cohomology with coefficients killed by p.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc; ≤-refl)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Sn using (S₊; ptSn)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.TorsionTransfer using (Inverse)
open import MooreUnitLayers using (Trivial; DegreeOf; module Pair; module By)
open import PrimeCofibreTransfer using (Comparison)
open import CircleFiltration using (dim; module On)
import FourteenCircleLayer as L
import MooreCyclic

module Terminal (r : ℕ) = MooreCyclic.Model (3 + r · 2) (3 + r)

Units : ℕ → ℕ → Type₁
Units p r = (k : ℕ) → k ≤ r → Inverse p (2 + k)

module At (p : ℕ) where
  Maps : ℕ → Type₀ → Type₁
  Maps r X = Σ[ f ∈ (X → typ (Terminal.Y r)) ] Comparison p f

  Model : ℕ → Type₁
  Model r = Σ[ X ∈ Pointed₀ ] Σ[ i ∈ (typ X → R) ]
    isConnectedFun (7 + r · 2) i × isConnected 4 (typ X) × Maps r (typ X)

  private
    Last : ℕ → Type₀ → Type₁
    Last zero X = Unit*
    Last (suc r) X = Units p r → T.∥ Maps r X ∥₁

    Stage : ℕ → Type₀ → Type₁
    Stage r X = X × isConnected 4 X × (Units p r → Trivial p X) × Last r X

    abstract
      first : (u : S₊ 3 → S₊ 3) → DegreeOf 2 u 2 → Stage 0 (P.cofib u)
      first u d = pt (P.cofib∙ u) , L.first u , (λ e → By.moore p 1 2 u d (e 0 ≤-refl)) , tt*

      advance : (r : ℕ) {X : Type₀} (u : S₊ (dim r) → X) (v : S₊ (suc (dim r)) → P.cofib u) →
        DegreeOf (dim r) (collapse ∘ v) (3 + r) → Stage r X → Stage (suc r) (P.cofib v)
      advance r u v d (_ , c , h , _) = pt (P.cofib∙ v) , L.Pair.next (r · 2) u v c ,
        (λ e → M.erase p (e (suc r) ≤-refl) (h (λ k j → e k (≤-suc j)))) ,
        (λ e → M.retain p (h e))
        where module M = Pair (r · 2) (2 + r) u v d

    module F = On Stage first advance

  abstract
    model : (r : ℕ) → Units p r → T.∥ Model r ∥₁
    model r e = T.rec T.squash₁ (λ { (X , i , c , x , conn , _ , last) →
      T.map (λ h → (X , x) , i , c , conn , h) (last e) }) (F.cover (suc r))
