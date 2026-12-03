{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ConeLoopRepresentativeTransposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Cubical.Homotopy.Group.LES as LES
import HopfInvariantOne.Geometry.StrictArrowLoopRelativeScore as Raw
import HopfInvariantOne.Geometry.StrictPrecomposedConeScore as Pre
import HopfInvariantOne.Geometry.SingleLoopPinnedCoordinate as Pin
import HopfInvariantOne.Geometry.OneLoopFiberObservationEquivalence as Native
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.RelativeLoopShift as Fiber
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L

module General {A B P : Pointed₀} (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P) where
  low = Ω→ (L.iterated-extension 1 f q h) ∘∙ CG.Cogap.relative-loop (Ω→ f)
  high = Ω→ (Cone.PointedArrow.specified-extension f q h) ∘∙ CG.Cogap.relative-loop f
  back = ≃∙map (Fiber.fiber-loop-equivalence 1 f)
  flip : Ω (Ω P) →∙ Ω (Ω P)
  flip = flipSquare , refl
  Identity = low ≡ flip ∘∙ (Ω→ high ∘∙ back)

module Strict (A : Pointed₀) (B : Type₀) (f : typ A → B) {P : Pointed₀}
  (q : (B , f (pt A)) →∙ P) (h : q ∘∙ (f , refl) ≡ const∙ A P) where
  private
    module R = Raw.At A B f using (p; B₀; module Cone; formula; native; back-on-loop)
    module G = General R.p q h using (low; high; flip; back; Identity)
    H : (x : typ A) → pt P ≡ q .fst (f x)
    H x i = h (~ i) .fst x
    observed : R.B₀ →∙ P
    observed = q .fst , sym (H (pt A))
    module N = Native.Fiber observed using (inclusion; F; null)
    module T = Raw.At N.F B (N.inclusion .fst) using (module Cone; formula; native; back-on-loop)
    module Z = Pin.Pair observed using (upper; module H; module N)
    a : typ A → typ N.F
    a x = f x , sym (H x)
    module V = Pre.Cone A a (N.inclusion .fst) (pt P) (q .fst) (λ z → sym (z .snd)) using (on-raw; on-upper)
    module I = Pre.Arrow A a (N.inclusion .fst) using (fiber-map)
    module J = Pre.Arrow (Ω A) (cong a) (cong (N.inclusion .fst)) using (fiber-map)
    agrees : CG.Cogap.relative-loop N.inclusion ≡ Z.H.relative-loop
    agrees = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ { (x , p) →
      cong (push x ∙_) (cong (cong inr p ∙_) (sym (lUnit (sym (push (pt N.F))))))
      ∙ assoc (push x) (cong inr p) (sym (push (pt N.F))) })
    high : G.high ≡ Z.upper ∘∙ I.fiber-map
    high = V.on-upper ∙ cong (λ u → (Ω→ Z.H.evaluation ∘∙ u) ∘∙ I.fiber-map) agrees
    z' : typ (Ω (fiber∙ R.p)) → typ (Ω (fiber∙ N.inclusion))
    z' = cong (I.fiber-map .fst)
    on-high : (z : typ (Ω (fiber∙ R.p))) → Ω→ G.high .fst z ≡ Ω→ Z.upper .fst (z' z)
    on-high z = cong (λ w → Ω→ w .fst z) high ∙ cong (λ w → w .fst z) (Ω→∘∙ Z.upper I.fiber-map)
      ∙ cong (Ω→ Z.upper .fst) (sym (rUnit (z' z)))
    on-loop : (z : typ (Ω (fiber∙ R.p))) → G.low .fst (R.native z) ≡ flipSquare (Ω→ G.high .fst (G.back .fst (R.native z)))
    on-loop z = R.Cone.computes q h z ∙ cong (λ w → w .fst (R.formula z)) V.on-raw
      ∙ sym (T.Cone.computes observed N.null (z' z))
      ∙ cong (λ w → w .fst (T.native (z' z))) (Pin.comparison observed)
      ∙ cong flipSquare (cong (Ω→ Z.upper .fst) (T.back-on-loop (z' z))
        ∙ sym (on-high z) ∙ cong (Ω→ G.high .fst) (sym (R.back-on-loop z)))
  abstract
    comparison : G.Identity
    comparison = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
      sym (cong (G.low .fst) (Iso.sec (LES.ΩFibreIso R.p) x)) ∙ on-loop (Iso.inv (LES.ΩFibreIso R.p) x)
      ∙ cong ((G.flip ∘∙ (Ω→ G.high ∘∙ G.back)) .fst) (Iso.sec (LES.ΩFibreIso R.p) x))

comparison : {A B P : Pointed₀} (f : A →∙ B) (q : B →∙ P) (h : q ∘∙ f ≡ const∙ A P) → General.Identity f q h
comparison {A} {B} {P} = →∙J (λ b f → (q : (typ B , b) →∙ P) (h : q ∘∙ f ≡ const∙ A P) → General.Identity f q h)
  (λ f → Strict.comparison A (typ B) f {P = P})
