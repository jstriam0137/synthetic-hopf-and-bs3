{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimCrossAxes where

-- The two axes split π₁₇ of the map from the wedge
-- to the product. Exactness then detects the mixed attaching class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_; ΣPathP; ≡-×)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (⋁↪)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Whitehead using (Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInjective; IsGroupHom)
open import HopfKernel.AttachmentKernel using (post-injective)
import CrossAttachment as C
import SuspendedClasses as SC
open IsGroupHom

-- Converse to the surjectivity test for a cell attachment. Here
-- injectivity of the Blakers–Massey gap costs one extra degree.
module Attachment (n a b : ℕ) (range : a + b ≡ suc n + 2)
    {A Z : Pointed₀} (cA : isConnected (suc a) (typ A))
    (h : A →∙ Z) (ch : isConnectedFun (suc b) (fst h)) where
  Y : Pointed₀
  Y = P.cofib (fst h) , P.inl tt
  j : Z →∙ Y
  j = P.inr , sym (cong P.inr (snd h)) ∙ sym (P.push (pt A))

  private
    module L = π'LES j
    module BM = BlakersMassey□ (λ _ → tt) (fst h) a b
      (isConnected→isConnectedFun _ cA) ch

    reverse : Iso (Σ (Unit × typ Z) BM.PushoutPath×) (typ L.fib)
    Iso.fun reverse ((tt , z) , p) = z , sym p
    Iso.inv reverse (z , p) = (tt , z) , sym p
    Iso.sec reverse _ = refl
    Iso.ret reverse _ = refl

    gap : A →∙ L.fib
    fst gap = Iso.fun reverse ∘ BM.toPullback
    snd gap = ΣPathP (snd h , compPath-filler' (sym (cong P.inr (snd h))) (sym (P.push (pt A))))

    mono : isInjective (π'∘∙Hom n gap)
    mono = post-injective n gap (subst (λ k → isConnectedFun k (fst gap)) range
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
        BM.isConnected-toPullback))

    agrees : (x : π' (suc n) A) →
      fst (L.fib→A n) (fst (π'∘∙Hom n gap) x) ≡ fst (π'∘∙Hom n h) x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd h)))))

  abstract
    injects : isSurjective (π'∘∙Hom (suc n) j) → isInjective (π'∘∙Hom n h)
    injects onto x p = mono x (T.rec (ST.squash₂ _ _) (λ { (v , t) →
      sym t ∙ L.Im-A→B⊂Ker-B→fib n v (onto v) })
      (L.Ker-fib→A⊂Im-B→fib n _ (agrees x ∙ p)))

private
  open C using (Top; attach)
  abstract
    connected : isConnected 4 (typ C.W)
    connected = isConnectedFun→isConnected 4
      (isConnectedFunCancel (P.inr {f = λ _ → ptSn 7} {g = λ _ → ptSn 10}) (λ _ → tt) 3
        (inrConnected 3 (λ _ → ptSn 7) (λ _ → ptSn 10)
          (isConnectedPoint 3 (isConnectedSubtr 4 4 (sphereConnected 7)) _))
        (isConnected→isConnectedFun 4 (isConnectedSubtr 4 7 (sphereConnected 10))))

    join-connected : isConnected 17 (typ Top)
    join-connected = isConnectedRetractFromIso 17 (IsoSphereJoin 6 9) (sphereConnected 16)

    high : isConnectedFun 3 (fst attach)
    high = isConnectedFunCancel' (fst attach) (λ _ → tt) 3
      (isConnected→isConnectedFun 4 connected)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 14 join-connected))

  module W where
    V = π'Gr 16 C.W
    L : S₊∙ 7 →∙ C.W
    L = P.inl , refl
    R : S₊∙ 10 →∙ C.W
    R = P.inr , sym (P.push tt)
    i = π'∘∙Hom 16 L
    j = π'∘∙Hom 16 R

  module B = Attachment 15 16 2 refl join-connected attach high

  prod : typ C.W → S₊ 7 × S₊ 10
  prod = ⋁↪ {A = S₊∙ 7} {B = S₊∙ 10}

  e : typ B.Y ≃ (S₊ 7 × S₊ 10)
  e = compEquiv P.pushoutSwitchEquiv
    (isoToEquiv (invIso (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9))))

  abstract
    compare : (x : typ C.W) → fst e (fst B.j x) ≡ prod x
    compare = funExt⁻ (Susp×Susp→cofibW≡ (S₊ 6) (S₊ 9) (ptSn 6) (ptSn 9))

  module Product (Space : Pointed₀) (conn : isConnected 3 (typ Space))
      (into : C.W →∙ Space) (chart : typ Space ≃ (S₊ 7 × S₊ 10))
      (on-base : (x : typ C.W) → fst chart (fst into x) ≡ prod x) where
    origin : fst chart (pt Space) ≡ (ptSn 7 , ptSn 10)
    origin = cong (fst chart) (sym (snd into)) ∙ on-base (pt C.W)
    l : Space →∙ S₊∙ 7
    l = fst ∘ fst chart , cong fst origin
    r : Space →∙ S₊∙ 10
    r = snd ∘ fst chart , cong snd origin
    left = π'∘∙Hom 16 l
    right = π'∘∙Hom 16 r
    collapse = π'∘∙Hom 16 into
    G = π'Gr 16 Space
    H = π'Gr 16 (S₊∙ 7)
    K = π'Gr 16 (S₊∙ 10)
    module X = GroupStr (snd W.V)
    module A = GroupStr (snd H)
    module Z = GroupStr (snd K)
    module Y = GroupStr (snd G)
    section : fst G → fst W.V
    section x = fst W.i (fst left x) X.· fst W.j (fst right x)

    abstract
      joint : (x y : fst G) → fst left x ≡ fst left y → fst right x ≡ fst right y → x ≡ y
      joint = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _))
        λ f g p q → T.rec2 (ST.squash₂ _ _) (λ u v →
          SC.pointed conn f g
            (funExt λ z → sym (retEq chart (fst f z)) ∙ cong (invEq chart)
              (≡-× (cong (λ b → fst b z) u) (cong (λ b → fst b z) v)) ∙ retEq chart (fst g z)))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = l ∘∙ f} {b = l ∘∙ g}) p)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = r ∘∙ f} {b = r ∘∙ g}) q)

      split : (x : fst G) → fst collapse (section x) ≡ x
      split x = pres· (snd collapse) (fst W.i (fst left x)) (fst W.j (fst right x)) ∙ joint total x low high'
        where
        total : fst G
        total = fst collapse (fst W.i (fst left x)) Y.· fst collapse (fst W.j (fst right x))
        low : fst left total ≡ fst left x
        low = pres· (snd left) (fst collapse (fst W.i (fst left x))) (fst collapse (fst W.j (fst right x)))
          ∙ cong₂ A._·_ (p (fst left x)) (q (fst right x)) ∙ A.·IdR _
          where
          p : (a : fst H) → fst left (fst collapse (fst W.i a)) ≡ a
          p = ST.elim (λ _ → ST.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
            _ _ (funExt λ t → cong fst (on-base (P.inl (fst u t))))
          q : (a : fst K) → fst left (fst collapse (fst W.j a)) ≡ A.1g
          q = ST.elim (λ _ → ST.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
            _ _ (funExt λ t → cong fst (on-base (P.inr (fst u t))))
        high' : fst right total ≡ fst right x
        high' = pres· (snd right) (fst collapse (fst W.i (fst left x))) (fst collapse (fst W.j (fst right x)))
          ∙ cong₂ Z._·_ (p (fst left x)) (q (fst right x)) ∙ Z.·IdL _
          where
          p : (a : fst H) → fst right (fst collapse (fst W.i a)) ≡ Z.1g
          p = ST.elim (λ _ → ST.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 8 (sphereConnected 10))
            _ _ (funExt λ t → cong snd (on-base (P.inl (fst u t))))
          q : (a : fst K) → fst right (fst collapse (fst W.j a)) ≡ a
          q = ST.elim (λ _ → ST.isSetPathImplicit) λ u → SC.pointed (isConnectedSubtr 3 8 (sphereConnected 10))
            _ _ (funExt λ t → cong snd (on-base (P.inr (fst u t))))


    onto : isSurjective collapse
    onto x = T.∣ section x , split x ∣₁

  module Q = Product B.Y (isConnectedSubtr 3 1 (isConnectedCofib 2 high)) B.j e compare

abstract
  injective : isInjective C.a
  injective = B.injects Q.onto
