{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongMooreTop where

-- On the final pair (17,18) the absolute attachment degree controls
-- π₁₇. The based map is arbitrary, including its chosen pointing.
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
open import HopfKernel.AttachmentKernel using (post-surjective)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)

D = π'Gr 16 (S₊∙ 17)
unit : fst D
unit = ST.∣ idfun∙ _ ∣₂
Degree : (S₊∙ 17 →∙ S₊∙ 17) → ℕ → Type₀
Degree f d = Σ[ k ∈ ℤ ] Σ[ p ∈ abs k ≡ d ] ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit

private
  open IsGroupHom

  positive : (G : Group₀) (v : fst G) (k : ℤ) →
    k ℤ[ G ]· v ≡ GroupStr.1g (snd G) → pos (abs k) ℤ[ G ]· v ≡ GroupStr.1g (snd G)
  positive G v (pos n) p = p
  positive G v (negsuc n) p = sym (GroupTheory.invInv G _)
    ∙ cong (GroupStr.inv (snd G)) (sym (ℤ·-negsuc G n v) ∙ p) ∙ GroupTheory.inv1g G

  module For (f : S₊∙ 17 →∙ S₊∙ 17) where
    open Cone.On 16 (fst f) hiding (R; ∂; push; cover; exact)
    R = π'∘∙Hom 15 rim
    ∂ = Q.B→fib 15
    push = Q.A→B 16
    cover : isSurjective R
    cover = post-surjective 15 rim (isConnectedFunSubtr 17 16 _ connected)
    exact = Q.Ker-B→fib⊂Im-A→B 15
    G = π'Gr 16 Y
    module H = GroupStr (snd G)
    adjust : X ≃∙ S₊∙ 17
    adjust = idEquiv _ , snd f
    iso = π'Iso 16 adjust
    send = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv iso)) push
    step : fst (π'Gr 16 X)
    step = ST.∣ (fst f , refl) ∣₂

    abstract
      onto : isSurjective send
      onto x = T.map (λ { (v , eq) → fst (fst iso) v ,
         cong (fst push) (retEq (fst iso) v) ∙ eq })
        (exact x (T.rec (ST.squash₂ _ _)
          (λ { (z , e) → sym e ∙ cong (fst R) (isContr→isProp
            (connected-pi'-contractible {A = S₊∙ 17} 15 (sphereConnected 17)) z (1π' 16)) ∙ pres1 (snd R) })
          (cover (fst ∂ x))))

      null : isInKer send ST.∣ f ∣₂
      null = cong (fst send) (cong ST.∣_∣₂ (ΣPathP (refl , lUnit (snd f))))
        ∙ cong (fst push) (retEq (fst iso) step)
        ∙ Q.Im-fib→A⊂Ker-A→B 16 step T.∣ ST.∣ rim ∣₂ ,
          cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl))) ∣₁

      control : (k : ℤ) → ST.∣ f ∣₂ ≡ k ℤ[ D ]· unit → Exponent (abs k) G
      control k eq x = T.rec (H.is-set _ _) (λ { (z , p) →
        cong (fst scale) (sym p ∙ cong (fst send) (snd (πₙ'Sⁿ-gen-by-idfun 16 z))
          ∙ homPresℤ· send unit (fst (πₙ'Sⁿ-gen-by-idfun 16 z)))
        ∙ homPresℤ· scale (fst send unit) (fst (πₙ'Sⁿ-gen-by-idfun 16 z))
        ∙ cong (fst (πₙ'Sⁿ-gen-by-idfun 16 z) ℤ[ G ]·_) kill
        ∙ rUnitℤ· G (fst (πₙ'Sⁿ-gen-by-idfun 16 z)) }) (onto x)
        where
        scale : GroupHom G G
        scale = (pos (abs k) ℤ[ G ]·_) , makeIsGroupHom
          (ℤ·isHom (pos (abs k)) (Group→AbGroup G (π'-comm 15)))
        kill : isInKer scale (fst send unit)
        kill = positive G (fst send unit) k (sym (homPresℤ· send unit k)
          ∙ cong (fst send) (sym eq) ∙ null)

abstract
  top : (f : S₊∙ 17 →∙ S₊∙ 17) (d : ℕ) → Degree f d →
    Exponent d (π'Gr 16 (P.cofib∙ (fst f)))
  top f _ (k , p , q) = subst (λ n → Exponent n (π'Gr 16 (P.cofib∙ (fst f)))) p
    (For.control f k q)
