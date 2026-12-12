{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreTop where

-- On the final pair (9,10) the absolute attachment degree controls
-- π₉. The based map is arbitrary, including its chosen pointing.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.MooreCone as Cone

D = π'Gr 8 (S₊∙ 9)
unit : fst D
unit = ST.∣ idfun∙ _ ∣₂
Degree : (S₊∙ 9 →∙ S₊∙ 9) → ℕ → Type₀
Degree f d = Σ[ k ∈ ℤ ] Σ[ p ∈ abs k ≡ d ] ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit

private
  open IsGroupHom

  positive : (G : Group₀) (v : fst G) (k : ℤ) →
    k ℤ[ G ]· v ≡ GroupStr.1g (snd G) → pos (abs k) ℤ[ G ]· v ≡ GroupStr.1g (snd G)
  positive G v (pos n) p = p
  positive G v (negsuc n) p = sym (GroupTheory.invInv G _)
    ∙ cong (GroupStr.inv (snd G)) (sym (ℤ·-negsuc G n v) ∙ p) ∙ GroupTheory.inv1g G

  module For (f : S₊∙ 9 →∙ S₊∙ 9) where
    open Cone.On 8 (fst f)
    G = π'Gr 8 Y
    module H = GroupStr (snd G)
    adjust : X ≃∙ S₊∙ 9
    adjust = idEquiv _ , snd f
    iso = π'Iso 8 adjust
    send = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv iso)) push
    step : fst (π'Gr 8 X)
    step = ST.∣ (fst f , refl) ∣₂

    abstract
      onto : isSurjective send
      onto x = T.map (λ { (v , eq) → fst (fst iso) v ,
         cong (fst push) (retEq (fst iso) v) ∙ eq })
        (exact x (T.rec (ST.squash₂ _ _)
          (λ { (z , e) → sym e ∙ cong (fst R) (isContr→isProp
            (connected-pi'-contractible {A = S₊∙ 9} 7 (sphereConnected 9)) z (1π' 8)) ∙ pres1 (snd R) })
          (cover (8 , refl) (fst ∂ x))))

      null : isInKer send ST.∣ f ∣₂
      null = cong (fst send) (cong ST.∣_∣₂ (ΣPathP (refl , lUnit (snd f))))
        ∙ cong (fst push) (retEq (fst iso) step)
        ∙ Q.Im-fib→A⊂Ker-A→B 8 step T.∣ ST.∣ rim ∣₂ ,
          cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))) ∣₁

      control : (k : ℤ) → ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit → Exponent (abs k) G
      control k eq x = T.rec (H.is-set _ _) (λ { (z , p) →
        cong (fst scale) (sym p ∙ cong (fst send) (snd (πₙ'Sⁿ-gen-by-idfun 8 z))
          ∙ homPresℤ· send unit (fst (πₙ'Sⁿ-gen-by-idfun 8 z)))
        ∙ homPresℤ· scale (fst send unit) (fst (πₙ'Sⁿ-gen-by-idfun 8 z))
        ∙ cong (fst (πₙ'Sⁿ-gen-by-idfun 8 z) ℤ[ G ]·_) kill
        ∙ rUnitℤ· G (fst (πₙ'Sⁿ-gen-by-idfun 8 z)) }) (onto x)
        where
        scale : GroupHom G G
        scale = (pos (abs k) ℤ[ G ]·_) , makeIsGroupHom
          (ℤ·isHom (pos (abs k)) (Group→AbGroup G (π'-comm 7)))
        kill : isInKer scale (fst send unit)
        kill = positive G (fst send unit) k (sym (homPresℤ· send unit k)
          ∙ cong (fst send) (sym eq) ∙ null)

abstract
  top : (f : S₊∙ 9 →∙ S₊∙ 9) (d : ℕ) → Degree f d →
    Exponent d (π'Gr 8 (P.cofib∙ (fst f)))
  top f _ (k , p , q) = subst (λ n → Exponent n (π'Gr 8 (P.cofib∙ (fst f)))) p
    (For.control f k q)
