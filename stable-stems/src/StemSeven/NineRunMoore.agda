{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunMoore where

-- At the degree-three pair the only possible class in degree eight
-- comes from S⁵. It is killed by three. Degrees six and seven vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; retEq; invEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; snotz)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; isIntegralℤ; ·Comm)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun≤; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import StemSeven.CircleExponents using (Exponent; four; five)
open import StemSeven.EtaPre using (module With)
open import StemSeven.ThirdMap using (D; unit; Degree)
import StemSeven.MooreCone as Cone
import StemSeven.ConeDivisor as Div

private
  module Small (G : Group₀) where
    module H = GroupStr (snd G)
    positive : (x : fst G) (d : ℤ) → d ℤ[ G ]· x ≡ H.1g → pos (abs d) ℤ[ G ]· x ≡ H.1g
    positive x (pos _) p = p
    positive x (negsuc n) p = sym (GroupTheory.invInv G _)
      ∙ cong H.inv (sym (ℤ·-negsuc G n x) ∙ p) ∙ GroupTheory.inv1g G

    odd : Exponent 2 G → (x : fst G) → pos 3 ℤ[ G ]· x ≡ H.1g → x ≡ H.1g
    odd ex x p = sym (cong (x H.·_) (ex x) ∙ H.·IdR x) ∙ p

  step : (m n : ℕ) → 1 ≤ ((m + suc m) ∸ n) → Exponent 2 (π'Gr n (S₊∙ (suc m))) →
    Exponent 2 (π'Gr (suc n) (S₊∙ (suc (suc m))))
  step m n c e = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    T.rec (ST.squash₂ _ _) (λ { (g , p) →
      let E = suspMapπ'Hom {A = S₊∙ (suc m)} n in
      cong (pos 2 ℤ[ π'Gr (suc n) (S₊∙ (suc (suc m))) ]·_) (sym (cong ST.∣_∣₂ p))
        ∙ sym (homPresℤ· E ST.∣ g ∣₂ (pos 2)) ∙ cong (fst E) (e _) ∙ IsGroupHom.pres1 (snd E) })
      (isConnectedSuc→isSurjection {n = 0}
        (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap n m)) f)

  six-five : Exponent 2 (π'Gr 5 (S₊∙ 5))
  six-five = step 3 4 (2 , refl) (step 2 3 (1 , refl) four)
  seven-five : Exponent 2 (π'Gr 6 (S₊∙ 5))
  seven-five = step 3 5 (1 , refl) (step 2 4 (0 , refl) five)

module On (f : S₊∙ 5 →∙ S₊∙ 5) (deg : Degree f) where
  open Cone.On 4 (fst f)
  A = S₊∙ 5
  private
    d = fst deg
    a = fst (snd deg)
    p = snd (snd deg)
    adjust : X ≃∙ A
    adjust = idEquiv _ , snd f
    open IsGroupHom

    module At (m : ℕ) where
      iso = π'Iso m adjust
      down = Q.fib→A m
      entry = π'∘∙Hom m rim
      project = π'∘∙Hom m f
      rebase = GroupEquiv→GroupHom iso
      forward = fst rebase
      G = π'Gr m A
      K = π'Gr m Y
      read = Q.A→B m

      abstract
        compare : (x : fst G) → fst project x ≡ forward (fst down (fst entry x))
        compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
          (cong (_∘∙ u) e ∙ ∘∙-assoc adj ((fst , refl) ∘∙ rim) u
            ∙ cong (adj ∘∙_) (∘∙-assoc (fst , refl) rim u))
          where
          adj : X →∙ A
          adj = fst (fst adjust) , snd adjust
          e : f ≡ adj ∘∙ ((fst , refl) ∘∙ rim)
          e = ΣPathP (refl , lUnit (snd f) ∙ cong (_∙ snd f) (rUnit refl))

        onto : suc m + 1 ≤ 9 → isInjective project → isSurjective (Q.A→B (suc m))
        onto c inj x = Q.Ker-B→fib⊂Im-A→B m x
          (T.rec (ST.squash₂ _ _) (λ { (u , e) →
            sym e ∙ cong (fst entry) (inj u (compare u ∙ cong forward
              (cong (fst down) e ∙ Q.Im-B→fib⊂Ker-fib→A m _ T.∣ x , refl ∣₁)
                ∙ pres1 (snd rebase))) ∙ pres1 (snd entry) })
          (post-surjective m rim (isConnectedFun≤ _ _ _ c connected) (fst (Q.B→fib m) x)))

    module DegreeAt (m : ℕ) (c : 1 ≤ (7 ∸ m)) where
      open At (suc m)
      abstract
        scale : (x : fst G) → fst project x ≡ d ℤ[ G ]· x
        scale = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          T.rec (ST.squash₂ _ _) (λ { (β , q) →
            let by = With.At.by β A in
            cong (fst project) (sym (cong ST.∣_∣₂ q))
              ∙ cong (fst by) p ∙ homPresℤ· by unit d
              ∙ cong (d ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idʳ (suspMap m β) ∙ q)) })
          (isConnectedSuc→isSurjection {n = 0}
            (isConnectedFun≤ 1 _ _ c (isConnectedSuspMap m 3)) v)

        faithful : Exponent 2 G → isInjective project
        faithful ex x h = Small.odd G ex x
          (cong (λ k → pos k ℤ[ G ]· x) (sym a) ∙ Small.positive G x d (sym (scale x) ∙ h))

        from-bottom : (x : π' (suc (suc m)) X) → pos 3 ℤ[ K ]· fst read x ≡ 1π' _
        from-bottom x = cong (λ k → pos k ℤ[ K ]· fst read x) (sym a)
          ∙ Small.positive K (fst read x) d
            (sym (homPresℤ· read x d) ∙ Q.Im-fib→A⊂Ker-A→B (suc m) _
              T.∣ fst entry (forward x) ,
                sym (retEq (fst iso) _) ∙ cong (invEq (fst iso))
                  (sym (compare (forward x)) ∙ scale (forward x) ∙ sym (homPresℤ· rebase x d))
                  ∙ retEq (fst iso) _ ∣₁)

        high : isSurjective read → Exponent 3 K
        high cover x = T.rec (ST.squash₂ _ _) (λ { (y , q) →
          cong (pos 3 ℤ[ K ]·_) (sym q) ∙ from-bottom y }) (cover x)

        vanishes : Exponent 2 G → isSurjective read → (x : fst K) → x ≡ 1π' _
        vanishes ex cover z = Small.odd K two z (high cover z)
          where
          two : Exponent 2 K
          two x = T.rec (ST.squash₂ _ _) (λ { (y , q) →
            cong (pos 2 ℤ[ K ]·_) (sym q) ∙ sym (homPresℤ· read y (pos 2))
              ∙ cong (fst read) (sym (retEq (fst iso) _) ∙ cong (invEq (fst iso))
                (homPresℤ· rebase y (pos 2) ∙ ex (forward y) ∙ sym (pres1 (snd rebase)))
                  ∙ retEq (fst iso) _) ∙ pres1 (snd read) }) (cover x)

    module Six = DegreeAt 4 (2 , refl)
    module Seven = DegreeAt 5 (1 , refl)
    module Eight = DegreeAt 6 (0 , refl)
    abstract
      injective : isInjective (At.project 4)
      injective x h =
        let k , eq = πₙ'Sⁿ-gen-by-idfun 4 x
            r = At.project 4
            prod = Div.Sphere.product 4 (pos 0) k d ST.∣ f ∣₂
              (sym h ∙ cong (fst r) eq ∙ homPresℤ· r unit k
                ∙ cong (k ℤ[ D ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f))) p
        in eq ∙ cong (_ℤ[ D ]· unit)
          (isIntegralℤ d k (·Comm d k ∙ prod) (λ q → snotz (sym a ∙ cong abs q)))

  abstract
    six : (x : π' 6 Y) → x ≡ 1π' 6
    six = Six.vanishes six-five (At.onto 4 (3 , refl) injective)
    seven : (x : π' 7 Y) → x ≡ 1π' 7
    seven = Seven.vanishes seven-five (At.onto 5 (2 , refl) (Six.faithful six-five))
    eight : Exponent 3 (π'Gr 7 Y)
    eight = Eight.high (At.onto 6 (1 , refl) (Seven.faithful seven-five))

