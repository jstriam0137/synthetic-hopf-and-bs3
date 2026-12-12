{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SixRimBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (module ΩLES; module π'LES)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (multₗHom)
open import SixRimCalibration
import FirstColumnLoopBoundary as L
import MeridionalTwelve as M
import MeridionalTwelveCaps as Caps

private
  S = S₊∙ 7

  pointed : {A B : Pointed₀} (c : isConnected 3 (typ B))
    {f g : A →∙ B} → fst f ≡ fst g → PT.∥ f ≡ g ∥₁
  pointed c {f} {g} p = Tr.rec PT.squash₁ (λ q → PT.∣ ΣPathP (p , q) ∣₁)
    (fst (isConnectedPathP 1 (isConnectedPath 2 c _ _) _ _))

module Orbit {A B : Pointed₀} (h : A →∙ B) (f : S →∙ B)
  (conn : isConnected 3 (typ (π'LES.fib h))) where
  module H = π'LES h
  G = π'Gr 5 H.fib
  δf = fst (H.B→fib 5) ST.∣ f ∣₂

  orbit : Ω S →∙ H.fib
  orbit = ΩLES.ΩB→Ω^fibf h 0 ∘∙ Ω→ f

  private
    pr : U.fib →∙ Ω S
    pr = snd , refl
    e = orbit ∘∙ pr

    uni = fst (U.B→fib 5) ST.∣ idfun∙ S ∣₂

    square : PT.∥ e ∘∙ ΩLES.ΩB→Ω^fibf point-map 0 ≡ orbit ∥₁
    square = pointed conn (funExt λ q → cong (fst orbit) (sym (lUnit q)))

    natural : fst (π'∘∙Hom 5 e) uni ≡ δf
    natural = PT.rec (ST.squash₂ _ _) (λ p →
      L.Induce.on-boundary point-map h f e p 5 ST.∣ idfun∙ S ∣₂
      ∙ cong (λ v → fst (H.B→fib 5) ST.∣ v ∣₂) (∘∙-idˡ f)) square

    image : fst (π'∘∙Hom 5 e) ST.∣ universal-meridian ∣₂ ≡ ST.∣ orbit ∘∙ meridian ∣₂
    image = PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
      (pointed conn {f = e ∘∙ universal-meridian} {g = orbit ∘∙ meridian} refl)

  -- The sign is fixed by the universal point fibration, uniformly for h and f.
  meridian-boundary : SameSign G δf ST.∣ orbit ∘∙ meridian ∣₂
  meridian-boundary = subst2 (SameSign G) natural image
    (sign-map (π'∘∙Hom 5 e) universal-sign)

module North {B : Pointed₀} (h f : S →∙ B)
  (conn : isConnected 3 (typ (π'LES.fib h))) where
  module O = Orbit h f conn
  module C = Caps.Construction h f
  open O using (G; δf; orbit)
  F = π'LES.fib h

  -- Change the endpoint of the path supplied by the cap from f(N) to pt B.
  -- Thus this map is literally the cap's stored second vector and path.
  private
    rim : S₊ 6 → typ F
    rim v = fst (C.north-rim v) , snd (C.north-rim v) ∙ snd f

    agreement : (v : S₊ 6) → rim v ≡ fst (orbit ∘∙ M.half∙) v
    agreement v i = pt S , path i
      where
      a = snd h
      r = snd f
      y = cong (fst f) (Caps.half v)
      anchor = C.Two.anchor
      shorter : anchor ≡ a ∙ sym r
      shorter = cong₂ (λ p q → p ∙ sym q) (sym (lUnit a)) (sym (lUnit r))
      path : (anchor ∙ y) ∙ r ≡ a ∙ (sym r ∙∙ y ∙∙ r)
      path = cong (λ t → (t ∙ y) ∙ r) shorter ∙ sym (assoc (a ∙ sym r) y r)
        ∙ sym (assoc a (sym r) (y ∙ r)) ∙ cong (a ∙_) (sym (doubleCompPath≡compPath (sym r) y r))

  pointed-north-rim : S₊∙ 6 →∙ F
  fst pointed-north-rim = rim
  snd pointed-north-rim = agreement (pt (S₊∙ 6)) ∙ snd (orbit ∘∙ M.half∙)

  private
    rim-path : pointed-north-rim ≡ orbit ∘∙ M.half∙
    fst (rim-path i) v = agreement v i
    snd (rim-path i) = compPath-filler' (agreement (pt (S₊∙ 6))) (snd (orbit ∘∙ M.half∙)) (~ i)

  signed-north-rim : SameSign G (pos 6 ℤ[ G ]· δf) ST.∣ pointed-north-rim ∣₂
  signed-north-rim = subst (SameSign G (pos 6 ℤ[ G ]· δf)) compare
    (sign-map scale O.meridian-boundary)
    where
    scale = multₗHom (Group→AbGroup G (π'-comm 4 {A = F})) (pos 6)
    post = π'∘∙Hom 5 orbit
    compare : (pos 6 ℤ[ G ]· ST.∣ orbit ∘∙ meridian ∣₂) ≡ ST.∣ pointed-north-rim ∣₂
    compare = sym (homPresℤ· post ST.∣ meridian ∣₂ (pos 6))
      ∙ cong (fst post) (sym M.half-six) ∙ cong ST.∣_∣₂ (sym rim-path)
