{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveCoextensionCell where

-- A null composite with [ι₄,ι₄] supplies a coextension to J₂(S⁴).
-- Keep the collapse orientation of JamesBottomLift.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙; rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; σS)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join; join→Sphere; IsoSphereJoin)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Whitehead using ([_∣_]-pre)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfKernel.Brunerie using (module Quaternionic)
import StemSeven.JamesBottomLift as J
import StemSeven.EtaPre as Pre

private
  module W = Quaternionic
  pre = [_∣_]-pre {n = 3} {m = 3} (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4))

  -- The two presentations of the attachment, as in HopfKernel.Brunerie.
  fold-to-pre : (x : join (S₊ 3) (S₊ 3)) → fold⋁ (J.J₂.W x) ≡ fst pre x
  fold-to-pre (inl x) = refl
  fold-to-pre (inr x) = refl
  fold-to-pre (push a b i) j = helper j i
    where
    helper : cong (fold⋁ ∘ J.J₂.W) (push a b) ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    helper = cong-∙∙ fold⋁ _ _ _ ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

module Along {m : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ 7) where
  private
    j = sphere→Join 3 3 ∘ fst a

  module Fill (p : W.w ∘∙ a ≡ const∙ _ _) where
    private
      null : (x : S₊ (suc m)) → fold⋁ (J.J₂.W (j x)) ≡ ptSn 4
      null x = fold-to-pre (j x) ∙ cong (λ z → fst z x) p

      bottom : S₊ 4 → typ J.stage
      bottom = P.inr

      cap : (x : S₊ (suc m)) → P.inl tt ≡ bottom (fold⋁ (J.J₂.W (j x)))
      cap x = P.push (j x)

      path : (x : S₊ (suc m)) → pt J.stage ≡ P.inl tt
      path x = cong bottom (sym (null x)) ∙ sym (cap x)

    lift : S₊∙ (suc (suc m)) →∙ J.stage
    fst lift north = pt J.stage
    fst lift south = P.inl tt
    fst lift (merid x i) = path x i
    snd lift = refl

    private
      read : (x : S₊ (suc m)) → cong (fst J.collapse) (path x) ≡ merid (fst a x)
      read x = cong-∙ (fst J.collapse) (cong bottom (sym (null x))) (sym (cap x))
        ∙ sym (lUnit (merid (join→Sphere 3 3 (j x))))
        ∙ cong merid (Iso.sec (IsoSphereJoin 3 3) (fst a x))

      straight : J.collapse ∘∙ lift ≡ Pre.With.straight a
      fst (straight k) north = north
      fst (straight k) south = south
      fst (straight k) (merid x i) = read x k i
      snd (straight k) = sym (rUnit refl) k

    projection : J.collapse ∘∙ lift ≡ suspMap m a
    projection = straight ∙ Pre.With.to-normal a

  coextend : ST.∣ W.w ∘∙ a ∣₂ ≡ 1π' (suc m) →
    PT.∥ Σ[ u ∈ (S₊∙ (suc (suc m)) →∙ J.stage) ] J.collapse ∘∙ u ≡ suspMap m a ∥₁
  coextend p = PT.map (λ q → Fill.lift q , Fill.projection q)
    (Iso.fun ST.PathIdTrunc₀Iso p)
