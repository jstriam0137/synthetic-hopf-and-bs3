{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesEtaLift where

-- A lift of η₄ through the quotient J₂(S²) → S⁴.  On π₃ S² the
-- transformations x ↦ x η₃ and x ↦ η₂ E x agree on the Hopf generator,
-- so the Whitehead attachment composed with η₃ vanishes.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.HITs.Join using (join; inl; inr; push)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Whitehead
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedEtaChain using (η₃; η₄)
import JamesRimPrimaryLift as J
import HopfKernel.Brunerie as EHP
import StemSeven.EtaPre as Pre

module W = EHP.Critical 0
private
  post = π'∘∙Hom 3 HopfMap
  by = Pre.With.At.by HopfMap (S₊∙ 2)
  H = ST.∣ HopfMap ∣₂
  factor : (x : π' 3 (S₊∙ 2)) → fst by x ≡ fst post (fst W.E x)
  factor x = cong (fst by) p ∙ homPresℤ· by H k
    ∙ sym (homPresℤ· post ST.∣ η₃ ∣₂ k) ∙ cong (fst post)
      (sym (homPresℤ· W.E H k) ∙ cong (fst W.E) (sym p))
    where
    k = fst (π₂S³-gen-by-HopfMap x)
    p = snd (π₂S³-gen-by-HopfMap x)

square-eta : ST.∣ W.w ∘∙ η₃ ∣₂ ≡ 1π' 4
square-eta = factor W.square ∙ cong (fst post) W.square-suspends-to-zero
  ∙ IsGroupHom.pres1 (snd post)

private
  pre = [_∣_]-pre {n = 1} {m = 1} (idfun∙ (S₊∙ 2)) (idfun∙ (S₊∙ 2))

  fold-to-pre : (x : join (S₊ 1) (S₊ 1)) → fold⋁ (W.Model.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ W.Model.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

  module Build (zero : W.w ∘∙ η₃ ≡ const∙ _ _) where
    a = sphere→Join 1 1 ∘ fst η₃
    null : (x : S₊ 4) → north ≡ fold⋁ (W.Model.W (a x))
    null x = sym (fold-to-pre (a x) ∙ cong (λ g → fst g x) zero)

    into : S₊ 2 → typ J.stage
    into = P.inr
    glue : (x : S₊ 4) → P.inl tt ≡ into (fold⋁ (W.Model.W (a x)))
    glue x = P.push (a x)

    path : (x : S₊ 4) → pt J.stage ≡ P.inl tt
    path x = cong into (null x) ∙ sym (glue x)

    lift : S₊∙ 5 →∙ J.stage
    fst lift north = pt J.stage
    fst lift south = P.inl tt
    fst lift (merid x i) = path x i
    snd lift = refl

    over : (x : S₊ 4) → cong (fst J.collapse) (path x) ≡ merid (fst η₃ x)
    over x = cong-∙ (fst J.collapse) (cong into (null x)) (sym (glue x))
      ∙ sym (lUnit (merid (join→Sphere 1 1 (a x))))
      ∙ cong merid (Iso.sec (IsoSphereJoin 1 1) (fst η₃ x))

    straight : J.collapse ∘∙ lift ≡ Pre.With.straight η₃
    fst (straight k) north = north
    fst (straight k) south = south
    fst (straight k) (merid x j) = over x k j
    snd (straight k) = sym (rUnit refl) k

    covers : J.collapse ∘∙ lift ≡ η₄
    covers = straight ∙ Pre.With.to-normal η₃

eta-lift : isInIm (J.Q.A→B 4) ST.∣ η₄ ∣₂
eta-lift = PT.map (λ p → ST.∣ Build.lift p ∣₂ , cong ST.∣_∣₂ (Build.covers p))
  (Iso.fun ST.PathIdTrunc₀Iso square-eta)

attaching : (x : S₊ 3) → fold⋁ (J.J₂.W (sphere→Join 1 1 x)) ≡ fst W.w x
attaching x = fold-to-pre (sphere→Join 1 1 x)
