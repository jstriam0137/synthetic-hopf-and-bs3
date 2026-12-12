{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FixedDetection where

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base

private
  module ConeOrient where
    -- Change the orientation on the lower sphere only. The comparison
    -- of the two cones preserves the collapsed map to S⁶.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
    open import Cubical.Data.Int using (pos; negsuc; abs→⊎)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (merid)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
    open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
    open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
    open import StemSeven.PairCollapse using (inc; collapse)
    open import StemSeven.ThirdMap using (D; unit; Degree)

    private
      flip : S₊∙ 5 →∙ S₊∙ 5
      flip = -Π (idfun∙ _)
      scale : GroupHom D D
      scale = (pos 3 ℤ[ D ]·_) , makeIsGroupHom (ℤ·isHom (pos 3) (Group→AbGroup D (π'-comm 3)))

      abstract
        negative : (d : S₊∙ 5 →∙ S₊∙ 5) → ST.∣ d ∣₂ ≡ pos 3 ℤ[ D ]· unit →
          ST.∣ flip ∘∙ d ∣₂ ≡ negsuc 2 ℤ[ D ]· unit
        negative d e = let f = π'∘∙Hom 4 flip in
          cong (fst f) e ∙ homPresℤ· f unit (pos 3)
            ∙ cong (fst scale) (cong ST.∣_∣₂ (∘∙-idˡ flip))
            ∙ IsGroupHom.presinv (snd scale) unit ∙ sym (ℤ·-negsuc D 2 unit)

        orient : (d : S₊∙ 5 →∙ S₊∙ 5) → ST.∣ d ∣₂ ≡ pos 3 ℤ[ D ]· unit →
          (u : S₊∙ 5 →∙ S₊∙ 5) → Degree u →
          Σ[ h ∈ (S₊∙ 5 →∙ S₊∙ 5) ] ST.∣ h ∘∙ d ∣₂ ≡ ST.∣ u ∣₂
        orient d e u (k , a , p) with abs→⊎ k 3 a
        ... | inl r = idfun∙ _ , cong ST.∣_∣₂ (∘∙-idʳ d) ∙ e ∙ sym (p ∙ cong (_ℤ[ D ]· unit) r)
        ... | inr r = flip , negative d e ∙ sym (p ∙ cong (_ℤ[ D ]· unit) r)

      module Map (d u h : S₊ 5 → S₊ 5) (q : h ∘ d ≡ u) where
        r : P.cofib d → P.cofib u
        r (P.inl tt) = P.inl tt
        r (P.inr b) = P.inr (h b)
        r (P.push a i) = (P.push a ∙ cong (inc u) (sym (funExt⁻ q a))) i

        quotient : (x : P.cofib d) → collapse (r x) ≡ collapse x
        quotient (P.inl tt) = refl
        quotient (P.inr b) = refl
        quotient (P.push a i) j = (cong-∙ (collapse {u = u}) (P.push a)
          (cong (inc u) (sym (funExt⁻ q a))) ∙ sym (rUnit (merid a))) j i

    abstract
      compare : (d3 : S₊∙ 5 →∙ S₊∙ 5) → ST.∣ d3 ∣₂ ≡ pos 3 ℤ[ D ]· unit →
        (u : S₊∙ 5 →∙ S₊∙ 5) → Degree u →
        T.∥ Σ[ r ∈ (P.cofib (fst d3) → P.cofib (fst u)) ]
          ((z : P.cofib (fst d3)) → collapse (r z) ≡ collapse z) ∥₁
      compare d e u p = let h , q = orient d e u p in
        T.map (λ l → Map.r (fst d) (fst u) (fst h) (cong fst l) ,
          Map.quotient (fst d) (fst u) (fst h) (cong fst l)) (Iso.fun ST.PathIdTrunc₀Iso q)

-- A fixed coextension detects some map out of the positive Moore
-- pair. The map may vary when changing charts or orientations.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.EnhancedChain
open import StemSeven.ThirdSurvival using (Exact; J; survive)
open import StemSeven.FromThree using (S)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.ThirdExtension using (d3; degree)
open import StemSeven.FixedThird using (Coextension; M; projected)
open ConeOrient using (compare)
import Cubical.HITs.Susp
import StemSeven.ThirdCoextension as C
import StemSeven.TorsionTransfer as TT
import StemSeven.MiddleDegree as D
import StemSeven.LiftSix as Lift
import StemSeven.SixDetector as U
import StemSeven.ChainInjection as In
import StemSeven.SphereAction as A
import StemSeven.SeventhLoops as B

Hit : Coextension → Type₀
Hit y = Σ[ g ∈ (typ M → L) ] ¬ pos 5120 ℤ[ S ]· Sphere.value 8 (g ∘ fst (fst y)) ≡ 1π' 10

private
  abstract
    transfer : (X : Group₀) (f : GroupHom X S) (h : GroupHom X J) → isInjective f →
      (x : fst X) → Exact J (fst h x) → ¬ pos 5120 ℤ[ S ]· fst f x ≡ 1π' 10
    transfer X f h inj x (p , nz) e = nz
      (sym (snd (TT.inverse 3 5120 2 3413 refl) J (fst h x) p)
       ∙ cong (pos 2 ℤ[ J ]·_) (sym (homPresℤ· h x (pos 5120))
         ∙ cong (fst h) (inj _ (homPresℤ· f x (pos 5120) ∙ e))
         ∙ IsGroupHom.pres1 (snd h)) ∙ rUnitℤ· J (pos 2))

  conn : {A B : Type₀} (u : A → B) → isConnected 1 A → isConnected 2 B →
    isConnected 2 (P.cofib u)
  conn u ca cb = isConnectedCofib 0 (isConnectedFunCancel' u (λ _ → tt) 1
    (isConnected→isConnectedFun 2 cb) (isConnected→isConnectedFun 1 ca))

  module For (c : Enhanced) where
    open Enhanced c
    module X = U.For c
    module V = D.On t r₆ e₆ r₈ e₈
    module R = In.On t
    module H = A.Read.Along 8 R.X₁₀∙ R.f
    abstract
      connected₁₀ : isConnected 2 X.X₁₀
      connected₁₀ = conn a₉ (isConnectedSubtr 1 9 (sphereConnected 9))
        (conn a₈ (isConnectedSubtr 1 8 (sphereConnected 8))
        (conn a₇ (isConnectedSubtr 1 7 (sphereConnected 7))
        (conn a₆ (isConnectedSubtr 1 6 (sphereConnected 6))
        (conn a₅ (isConnectedSubtr 1 5 (sphereConnected 5))
        (conn a₄ (isConnectedSubtr 1 4 (sphereConnected 4))
        (conn a₃ (isConnectedSubtr 1 3 (sphereConnected 3))
        (isConnectedSubtr 2 2 (sphereConnected 3))))))))

      detect : (f : X.X₁₀ → B.L) (z : S₊ 9 → X.X₁₀) →
        Exact J (B.Sphere.value 8 (f ∘ z)) →
        ¬ pos 5120 ℤ[ S ]· Sphere.value 8 (R.f ∘ z) ≡ 1π' 10
      detect f z e p = Tr.rec isProp⊥ (λ b → transfer (π'Gr 8 R.X₁₀∙) H.read V'.read R.injective
        ST.∣ (z , b) ∣₂ (subst (Exact J) (V'.natural (z , b)) e)
        (cong (pos 5120 ℤ[ S ]·_) (sym (H.natural (z , b))) ∙ p))
        (fst (isConnectedPath 1 connected₁₀ (z (ptSn 9)) (pt R.X₁₀∙)))
        where
        module V' = B.Read.Along 8 R.X₁₀∙ f

      find : (y : Coextension) → T.∥ Hit y ∥₁
      find y = T.rec T.squash₁ (λ { (p , d) →
        T.rec T.squash₁ (λ { (r' , e) →
        T.rec T.squash₁ (λ { (s , q) →
        T.map (λ { (f , law) →
          (R.f ∘ X.incl ∘ s ∘ r') ,
          detect f (X.incl ∘ s ∘ r' ∘ fst (fst y)) (subst (Exact J)
            (sym (cong (B.Sphere.value 8) (funExt λ z →
              law (s (r' (fst (fst y) z))) ∙ cong (U.times ∘ U.δ) (q (r' (fst (fst y) z))
                ∙ cong (Cubical.HITs.Susp.suspFun (fst Lift.d8)) (e (fst (fst y) z))))))
            (survive Lift.d8 Lift.degree (C.projection d3 ∘∙ fst y) (projected y))) })
          X.exists }) (Lift.For.splitting c) })
          (compare d3 degree (V.u , p) d) }) V.degree₃

abstract
  hits : (y : Coextension) → T.∥ Hit y ∥₁
  hits y = T.rec T.squash₁ (λ c → For.find c y) stages
