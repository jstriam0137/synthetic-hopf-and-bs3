{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereWedgeKernel where

-- A homomorphism on the wedge factors through its left sphere
-- provided it kills the right sphere and the attaching product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (⋁↪; _⋁∙ₗ_)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Whitehead using (joinTo⋁; Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import StemSeven.JamesCyclicImage using (module Argument)
open import CellObstruction using (pointed)
import FibreConeExcision as Ex
import SuspendedClasses as SC
open IsGroupHom

-- Both sphere dimensions are at least seven. This suffices for the
-- first four degrees of the mixed column, including the attaching map.
module Spheres (p₀ q₀ : ℕ) where
  d = suc ((6 + p₀) + (6 + q₀))
  W = S₊∙ (7 + p₀) ⋁∙ₗ S₊∙ (7 + q₀)
  Top = J.join∙ (S₊∙ (6 + p₀)) (S₊∙ (6 + q₀))
  attach : Top →∙ W
  attach = joinTo⋁ {A = S₊∙ (6 + p₀)} {B = S₊∙ (6 + q₀)} , sym (P.push tt)
  L : S₊∙ (7 + p₀) →∙ W
  L = P.inl , refl
  R : S₊∙ (7 + q₀) →∙ W
  R = P.inr , sym (P.push tt)

  private
    prod : typ W → S₊ (7 + p₀) × S₊ (7 + q₀)
    prod = ⋁↪ {A = S₊∙ (7 + p₀)} {B = S₊∙ (7 + q₀)}
    l : W →∙ S₊∙ (7 + p₀)
    l = fst ∘ prod , refl
    r : W →∙ S₊∙ (7 + q₀)
    r = snd ∘ prod , refl

    abstract
      connected : isConnected 8 (typ W)
      connected = isConnectedFun→isConnected 8
        (isConnectedFunCancel (P.inr {f = λ _ → ptSn (7 + p₀)} {g = λ _ → ptSn (7 + q₀)}) (λ _ → tt) 7
          (inrConnected 7 (λ _ → ptSn (7 + p₀)) (λ _ → ptSn (7 + q₀)) (isConnectedPoint 7 (isConnectedSubtr' p₀ 8 (sphereConnected (7 + p₀))) _))
          (isConnected→isConnectedFun 8 (isConnectedSubtr' q₀ 8 (sphereConnected (7 + q₀)))))

      join-connected : isConnected (suc d) (typ Top)
      join-connected = isConnectedRetractFromIso (suc d) (IsoSphereJoin (6 + p₀) (6 + q₀)) (sphereConnected d)

      high : isConnectedFun 5 (fst attach)
      high = isConnectedFunCancel' (fst attach) (λ _ → tt) 5
        (isConnected→isConnectedFun 6 (isConnectedSubtr 6 2 connected))
        (isConnected→isConnectedFun 5 (isConnectedSubtr' (3 + (p₀ + (6 + q₀))) 5 join-connected))

  module At (n k t : ℕ) (range : d + k ≡ suc n + 1) (level : t + suc k ≡ 5) where
    V = π'Gr n W
    left = π'∘∙Hom n l
    right = π'∘∙Hom n r
    i = π'∘∙Hom n L
    j = π'∘∙Hom n R
    cross = π'∘∙Hom n attach

    private
      module X = GroupStr (snd V)
      module B = Ex.Attachment n d k range join-connected attach
        (isConnectedFunSubtr (suc k) t _ (subst (λ d → isConnectedFun d (fst attach)) (sym level) high))
      collapse = π'∘∙Hom n B.j
      e : typ B.Y ≃ (S₊ (7 + p₀) × S₊ (7 + q₀))
      e = compEquiv P.pushoutSwitchEquiv
        (isoToEquiv (invIso (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ (6 + p₀)) (S₊ (6 + q₀)) (ptSn (6 + p₀)) (ptSn (6 + q₀)))))

      abstract
        compare : (x : typ W) → fst e (fst B.j x) ≡ prod x
        compare = funExt⁻ (Susp×Susp→cofibW≡ (S₊ (6 + p₀)) (S₊ (6 + q₀)) (ptSn (6 + p₀)) (ptSn (6 + q₀)))

        both : (x : fst V) → isInKer left x → isInKer right x → isInKer collapse x
        both = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _))
          λ f p q → pointed (B.j ∘∙ f) (T.rec2 T.squash₁ (λ u v →
            T.∣ invEq e (ptSn (7 + p₀) , ptSn (7 + q₀)) , funExt (λ z →
              sym (retEq e _) ∙ cong (invEq e)
                (compare (fst f z) ∙ ≡-× (cong (λ b → fst b z) u) (cong (λ b → fst b z) v))) ∣₁)
            (Iso.fun (S.PathIdTrunc₀Iso {a = l ∘∙ f} {b = const∙ _ _}) p)
            (Iso.fun (S.PathIdTrunc₀Iso {a = r ∘∙ f} {b = const∙ _ _}) q))

        one : (a : π' (suc n) (S₊∙ (7 + p₀))) → fst left (fst i a) ≡ a
        one = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr' (5 + p₀) 3 (sphereConnected (7 + p₀))) _ _ refl

        two : (a : π' (suc n) (S₊∙ (7 + q₀))) → fst right (fst j a) ≡ a
        two = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr' (5 + q₀) 3 (sphereConnected (7 + q₀))) _ _ refl

        zero : (a : π' (suc n) (S₊∙ (7 + q₀))) → isInKer left (fst j a)
        zero = S.elim (λ _ → S.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr' (5 + p₀) 3 (sphereConnected (7 + p₀))) _ _ refl

        diff : {D : Group₀} (f : GroupHom V D) (x y : fst V) →
          fst f x ≡ fst f y → isInKer f (x X.· X.inv y)
        diff {D} f x y t = pres· (snd f) _ _
          ∙ cong (fst f x Y.·_) (presinv (snd f) _ ∙ cong Y.inv (sym t)) ∙ Y.·InvR _
          where module Y = GroupStr (snd D)

    module For {D : Group₀} (f : GroupHom V D)
        (arm : (x : π' (suc n) (S₊∙ (7 + q₀))) → isInKer f (fst j x))
        (mixed : (x : π' (suc n) Top) → isInKer f (fst cross x)) where
      abstract
        restrict : (x : fst V) → isInKer left x → isInKer f x
        restrict x p = Argument.transfer collapse f vanish x y
          (Cubical.Algebra.Group.Properties.GroupTheory.·CancelR (π'Gr n B.Y) (GroupStr.inv (snd (π'Gr n B.Y)) (fst collapse y))
            (sym (presinv-eq x y) ∙ both _ (diff left x y (p ∙ sym (zero _)))
              (diff right x y (sym (two _))) ∙ sym (GroupStr.·InvR (snd (π'Gr n B.Y)) _)))
          ∙ arm _
          where
          y : fst V
          y = fst j (fst right x)
          vanish : (x : fst V) → isInKer collapse x → isInKer f x
          vanish x p = T.rec (GroupStr.is-set (snd D) _ _) (λ { (w , t) → cong (fst f) (sym t) ∙ mixed w })
            (B.kernel x p)
          presinv-eq : (u v : fst V) → fst collapse (u X.· X.inv v) ≡
            GroupStr._·_ (snd (π'Gr n B.Y)) (fst collapse u) (GroupStr.inv (snd (π'Gr n B.Y)) (fst collapse v))
          presinv-eq u v = pres· (snd collapse) _ _
            ∙ cong (GroupStr._·_ (snd (π'Gr n B.Y)) (fst collapse u)) (presinv (snd collapse) v)

        reduce : (x : fst V) → fst f x ≡ fst f (fst i (fst left x))
        reduce x = Argument.transfer left f restrict x _ (sym (one _))
