{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StrictPrecomposedConeScore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CoherentCofiberCounit as Coherent
import HopfInvariantOne.Geometry.RawCofiberCounitNaturality as N

module Arrow (A : Pointed₀) {X B : Type₀} (a : typ A → X) (f : X → B) where
  X₀ : Pointed₀
  X₀ = X , a (pt A)
  B₀ : Pointed₀
  B₀ = B , f (pt X₀)
  g : A →∙ B₀
  g = f ∘ a , refl
  u : X₀ →∙ B₀
  u = f , refl
  fiber-map : fiber∙ g →∙ fiber∙ u
  fiber-map .fst (x , p) = a x , p
  fiber-map .snd = refl
  c = N.Precompose.cofiber-pre A a f
  private
    s = CG.Cogap.relative-loop g
    t = CG.Cogap.relative-loop u
    right : B → typ (cofib∙ (g .fst))
    right = inr
    right′ : B → typ (cofib∙ (u .fst))
    right′ = inr
    glue : (x : typ A) → pt (cofib∙ (g .fst)) ≡ right (g .fst x)
    glue = push
    glue′ : (x : X) → pt (cofib∙ (u .fst)) ≡ right′ (f x)
    glue′ = push
  abstract
    square : Ω→ c ∘∙ s ≡ t ∘∙ fiber-map
    square = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ { (x , p) →
      sym (rUnit (cong (c .fst) (s .fst (x , p))))
      ∙ cong-∙ (c .fst) (glue x) (cong right p ∙ CG.Cogap.quotient g .snd)
      ∙ cong (glue′ (a x) ∙_) (cong-∙ (c .fst) (cong right p) (CG.Cogap.quotient g .snd)
        ∙ cong (cong right′ p ∙_) (cong-∙ (c .fst) (cong right (refl {x = pt B₀})) (sym (glue (pt A))))) })
    read : {P : Pointed₀} (v : cofib∙ f →∙ P) → Ω→ (v ∘∙ c) ∘∙ s ≡ (Ω→ v ∘∙ t) ∘∙ fiber-map
    read v = cong (_∘∙ s) (Ω→∘∙ v c) ∙ ∘∙-assoc (Ω→ v) (Ω→ c) s
      ∙ cong (Ω→ v ∘∙_) square ∙ sym (∘∙-assoc (Ω→ v) t fiber-map)

module Cone (A : Pointed₀) {X B P : Type₀} (a : typ A → X) (f : X → B) (z : P) (q : B → P) (H : (x : X) → z ≡ q (f x)) where
  private
    module F = Coherent.RawCone (pt A) (f ∘ a) z q (H ∘ a) using (loop-cone∙)
    module G = Coherent.RawCone (a (pt A)) f z q H using (loop-cone∙)
    module M = Arrow A a f using (X₀; B₀; g; u; c; fiber-map; read)
    module T = Arrow (Ω A) (cong a) (cong {x = pt M.X₀} {y = pt M.X₀} f) using (g; u; c; fiber-map; read)
  raw-score = Ω→ F.loop-cone∙ ∘∙ CG.Cogap.relative-loop T.g
  target-score = Ω→ G.loop-cone∙ ∘∙ CG.Cogap.relative-loop T.u
  high-source = C.cofiber-extension∙ (f ∘ a) z q (H ∘ a)
  high-target = C.cofiber-extension∙ f z q H
  private
    low : F.loop-cone∙ ≡ G.loop-cone∙ ∘∙ T.c
    low = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ { (inl tt) → refl ; (inr v) → refl ; (push α i) → refl })
    high : high-source ≡ high-target ∘∙ M.c
    high = ΣPathP (funExt (λ { (inl tt) → refl ; (inr v) → refl ; (push x i) → refl }) , rUnit refl)
  abstract
    on-raw : raw-score ≡ target-score ∘∙ T.fiber-map
    on-raw = cong (λ h → Ω→ h ∘∙ CG.Cogap.relative-loop T.g) low ∙ T.read G.loop-cone∙
    on-upper : Ω→ high-source ∘∙ CG.Cogap.relative-loop M.g ≡ (Ω→ high-target ∘∙ CG.Cogap.relative-loop M.u) ∘∙ M.fiber-map
    on-upper = cong (λ h → Ω→ h ∘∙ CG.Cogap.relative-loop M.g) high ∙ M.read high-target
