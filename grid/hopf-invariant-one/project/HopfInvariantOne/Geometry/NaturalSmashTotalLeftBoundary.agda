{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalSmashTotalLeftBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.SmashInnerTensorSource as Geom
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.NaturalSmashTotalChart as Natural
import HopfInvariantOne.Geometry.NaturalTotalConeCollapse as Cut

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module J = Natural.At f g
  module C₀ = Cut.At (idfun∙ A ⋀→∙ g) (f ⋀→∙ idfun∙ C) (f ⋀→∙ idfun∙ D) (idfun∙ B ⋀→∙ g) (Grid.smash-square f g)
  module G = Geom.At f g
  private
    ge = ≃∙map J.single-factors
    i = C₀.induced
    r = Cof.connecting∙ C₀.R.relative
    δ = Cof.connecting∙ (J.S.S.attachment .fst)
    σ = G.D.S.forward
    up = suspFun∙ (G.N.S.forward .fst)
    q = Cof.connecting∙ (G.N.smash .fst)
    across = suspFun∙ C₀.collapse
  represents-collapse : J.forward ≡ ge ∘∙ i
  represents-collapse = sym (C₀.Post.commute J.T d)
    ∙ cong (_∘∙ i) (Iso.sec (J.R.For.mapping J.T) (idfun∙ J.T ∘∙ ge) ∙ ∘∙-idʳ ge)
    where d = Iso.fun (J.For.fields J.T) (idfun∙ J.T)
  partial : typ J.S.P → typ (A ⋀∙ cofib∙ (g .fst))
  partial x = G.N.S.forward .fst (C₀.collapse x)
  private
    one : G.tensor ∘∙ ge ≡ σ ∘∙ (up ∘∙ r)
    one = sym (∘∙-assoc G.tensor G.Fin.forward G.m)
      ∙ cong (_∘∙ G.m) (sym G.D.connecting-square)
      ∙ ∘∙-assoc σ q G.m
      ∙ cong (σ ∘∙_) (Cof.connecting-natural∙ C₀.R.relative (G.N.smash .fst)
        (G.N.S.forward .fst) (G.N.T.forward .fst) (λ x k → G.N.natural k .fst x))
    together : up ∘∙ across ≡ suspFun∙ partial
    together = sym (ΣPathP (suspFunComp (G.N.S.forward .fst) C₀.collapse , rUnit refl))
  boundary : G.tensor ∘∙ J.forward ≡ σ ∘∙ (suspFun∙ partial ∘∙ δ)
  boundary = cong (G.tensor ∘∙_) represents-collapse
    ∙ sym (∘∙-assoc G.tensor ge i) ∙ cong (_∘∙ i) one ∙ ∘∙-assoc σ (up ∘∙ r) i
    ∙ cong (σ ∘∙_) (∘∙-assoc up r i ∙ cong (up ∘∙_) C₀.connecting
      ∙ sym (∘∙-assoc up across δ) ∙ cong (_∘∙ δ) together)
