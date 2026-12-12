{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SuspendedRimSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; posNotnegsuc; negsucNotpos)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; σSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (-Π; π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES; module ΩLES)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import GridSphereReflection using (reflection)
import ReflectionHopfInvariant as Ref
open import SixRimCalibration using (SameSign; meridian)
import SixRimBoundary as R

straight : (S₊∙ 6 →∙ S₊∙ 3) → S₊∙ 7 →∙ S₊∙ 4
straight θ = suspFun (fst θ) , refl

private
  natural : (θ : S₊∙ 6 →∙ S₊∙ 3) (x : S₊ 6)
    → cong (fst (straight θ)) (σSn 6 x) ≡ σSn 3 (fst θ x)
  natural θ x = cong-∙ (fst (straight θ)) (merid x) (sym (merid (pt (S₊∙ 6))))
    ∙ cong (λ z → merid (fst θ x) ∙ sym (merid z)) (snd θ)

  reflected : (θ : S₊∙ 6 →∙ S₊∙ 3) → reflection ∘∙ straight θ ≡ -Π (straight θ)
  fst (reflected θ k) north = north
  fst (reflected θ k) south = north
  fst (reflected θ k) (merid x j) = natural θ x (~ k) (~ j)
  snd (reflected θ k) = sym (rUnit refl) k

  self-negative : (z : ℤ) → z ≡ - z → z ≡ pos 0
  self-negative (pos zero) _ = refl
  self-negative (pos (suc n)) p = Empty.rec (posNotnegsuc (suc n) n p)
  self-negative (negsuc n) p = Empty.rec (negsucNotpos n (suc n) p)

invariant-zero : (θ : S₊∙ 6 →∙ S₊∙ 3) → fst (GroupHom-HopfInvariant-π' 2) ST.∣ straight θ ∣₂ ≡ pos 0
invariant-zero θ = self-negative _ (sym (Ref.Compare.reflection-preserves-invariant s)
  ∙ cong (λ x → fst H ST.∣ x ∣₂) (reflected θ) ∙ IsGroupHom.presinv (snd H) ST.∣ s ∣₂)
  where s = straight θ
        H = GroupHom-HopfInvariant-π' 2

module Boundary {A : Pointed₀} (h : A →∙ S₊∙ 4)
  (conn : isConnected 3 (typ (π'LES.fib h))) where
  module L = π'LES h
  F = L.fib
  G = π'Gr 5 F
  private
    exit-loop = ΩLES.ΩB→Ω^fibf h 0
    unit = toSuspPointed (S₊∙ 3)

  sphere-orbit : S₊∙ 3 →∙ F
  sphere-orbit = exit-loop ∘∙ unit

  suspend-boundary : (θ : S₊∙ 6 →∙ S₊∙ 3) →
    SameSign G (fst (L.B→fib 5) ST.∣ straight θ ∣₂) ST.∣ sphere-orbit ∘∙ θ ∣₂
  suspend-boundary θ = subst (SameSign G _) (cong ST.∣_∣₂ compare) O.meridian-boundary
    where
    module O = R.Orbit h (straight θ) conn
    inner : Ω→ (straight θ) ∘∙ meridian ≡ unit ∘∙ θ
    inner = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit _) ∙ natural θ x)
    compare : O.orbit ∘∙ meridian ≡ sphere-orbit ∘∙ θ
    compare = ∘∙-assoc exit-loop (Ω→ (straight θ)) meridian
      ∙ cong (exit-loop ∘∙_) inner ∙ sym (∘∙-assoc exit-loop unit θ)
