{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrescribedProbeTracks where

-- Put prescribed nullhomotopies on the first four coordinates of
-- the relative fibre. On the other six coordinates retain the exact
-- paths of the input, including their dependence on the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; Observations)
open import TwentyRelativeDomain using (P; coordinates)
open import ReflectedCoextension using (point)
import TwentyRelativeColumn
import ProbePartialFibre

module Over {W : Pointed₀} (o : Observations W (coordinates P)) where
  private module A = ProbePartialFibre.At o using (module Over)
  module C = Stage {X = W} {L = coordinates P} o
  private module E = TwentyRelativeColumn.E using (L; connected)

  module At (B : Pointed₀) (j : B →∙ W) where
    open A.Over B j using (F; p)
    Null : Fin 10 → Type
    Null i = fst (o i ∘∙ j) ≡ (λ _ → pt E.L i)
    module Given (a : Null (0 , tt)) (b : Null (1 , tt))
       (c : Null (2 , tt)) (d : Null (3 , tt)) where
      part : (y : typ F) (i : Fin 10) → fst (o i) (fst j (fst y)) ≡ pt E.L i
      part y (0 , tt) k = a k (fst y)
      part y (1 , tt) k = b k (fst y)
      part y (2 , tt) k = c k (fst y)
      part y (3 , tt) k = d k (fst y)
      part y (4 , tt) k = fst (snd y k)
      part y (5 , tt) k = fst (snd (snd y k))
      part y (6 , tt) k = fst (snd (snd (snd y k)))
      part y (7 , tt) k = fst (snd (snd (snd (snd y k))))
      part y (8 , tt) k = fst (snd (snd (snd (snd (snd y k)))))
      part y (9 , tt) k = snd (snd (snd (snd (snd (snd y k)))))
      section : typ F → typ C.next
      section y = fst j (fst y) , λ k i → part y i k

      Lifted = Σ[ g ∈ (F →∙ C.next) ] (fst g ≡ section) × (C.projection ∘∙ g ≡ j ∘∙ p)
      abstract
        obtain : isConnected 3 (typ W) → T.∥ Lifted ∥₁
        obtain cw = T.rec T.squash₁ step (inhabited (isConnectedPath 1 cy (section (pt F)) (pt C.next)))
          where
          cy : isConnected 2 (typ C.next)
          cy = connected-sigma 2 (isConnectedSubtr 2 1 cw)
            (λ x → isConnectedPath 2 (isConnectedSubtr 3 41 E.connected) (fst C.q x) (pt E.L))
          step : (u : section (pt F) ≡ pt C.next) → T.∥ Lifted ∥₁
          step u = T.map (λ e → (section , u) , refl , e)
            (Iso.fun ST.PathIdTrunc₀Iso (point cw (C.projection ∘∙ (section , u)) (j ∘∙ p) refl))
