{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DoubleSuspensionOrderAdjunction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙; cong-∙∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; suspFun∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (toSusp; ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCounitNaturality as N
import HopfInvariantOne.Geometry.ConnectingSuspensionOrder as Order
import HopfInvariantOne.Geometry.LoopCounitConnecting as U

module At {X P : Pointed₀} (f : X →∙ Ω (Ω P)) where
  private
    S = Susp∙ (typ X)
    SS = Susp∙ (typ S)
    module T = U.Universal S using (twist-adjunct; adj; suspended-factor)
    F : S →∙ Ω P
    F = Iso.fun ΩSuspAdjointIso f
    W : SS →∙ P
    W = Iso.fun ΩSuspAdjointIso F
    s = suspFun∙ (toSusp X)
    stem : north ≡ south
    stem = merid (pt S)
    edge : (t : I) → north ≡ stem t
    edge t j = stem (t ∧ j)
    raw : Susp (typ X) → typ (Ω P)
    raw north = refl
    raw south = refl
    raw (merid x t) j = F .fst (toSusp X x j) t
    strip : (y : Susp (typ X)) → cong (W .fst) (T.twist-adjunct (s .fst y)) ≡ raw y
    strip north = cong-∙∙ (W .fst) refl refl refl ∙ sym (rUnit refl)
    strip south = cong-∙∙ (W .fst) stem refl (sym stem) ∙ sym (rUnit refl)
    strip (merid x t) = cong-∙∙ (W .fst) (edge t) (λ j → merid (toSusp X x j) t) (sym (edge t)) ∙ sym (rUnit (raw (merid x t)))
    meridian : (x : typ X) → cong (F .fst) (toSusp X x) ≡ f .fst x
    meridian x = cong-∙ (F .fst) (merid x) (sym (merid (pt X)))
      ∙ cong (f .fst x ∙_) (cong sym (f .snd)) ∙ sym (rUnit (f .fst x))
  transposed : X →∙ Ω (Ω P)
  transposed .fst x = flipSquare (f .fst x)
  transposed .snd = cong flipSquare (f .snd)
  private
    first : (Ω→ W ∘∙ T.adj) ∘∙ s ≡ Iso.fun ΩSuspAdjointIso transposed
    first = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
      sym (rUnit (cong (W .fst) (T.twist-adjunct (s .fst y)))) ∙ strip y ∙ final y)
      where
      final : (y : Susp (typ X)) → raw y ≡ Iso.fun ΩSuspAdjointIso transposed .fst y
      final north = refl
      final south = refl
      final (merid x t) k j = meridian x k j t
  abstract
    computes : W ∘∙ Order.Order.change X ≡ Iso.fun ΩSuspAdjointIso (Iso.fun ΩSuspAdjointIso transposed)
    computes = sym (∘∙-assoc W T.suspended-factor (suspFun∙ (s .fst)))
      ∙ cong (_∘∙ suspFun∙ (s .fst)) (C.adjoint-postcompose T.adj W)
      ∙ N.adjoint-precompose (Ω→ W ∘∙ T.adj) s ∙ cong (Iso.fun ΩSuspAdjointIso) first
