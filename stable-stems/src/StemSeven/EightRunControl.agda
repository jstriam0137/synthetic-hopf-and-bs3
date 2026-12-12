{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EightRunControl where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.Pushout as P
import RelativeBottomAxes as A

private
  module EightRunAxis where
    -- The cone left when the S² coordinate of the product is ignored
    -- is the fibre of an equivalence of four-spheres.
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; ptSn)
    open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; join→Sphere)
    open import Cubical.HITs.Susp using (north; south; merid)

    private
      t : A.K → Unit
      t _ = tt
      Y = P.Pushout t t
      f : Y → S₊ 4
      f (P.inl tt) = south
      f (P.inr tt) = north
      f (P.push k i) = merid (join→Sphere 1 1 k) (~ i)

      j = IsoSphereJoin 1 1
      g : S₊ 4 → Y
      g north = P.inr tt
      g south = P.inl tt
      g (merid z i) = P.push (Iso.inv j z) (~ i)
      sec : (z : S₊ 4) → f (g z) ≡ z
      sec north = refl
      sec south = refl
      sec (merid z i) k = merid (Iso.sec j z k) i
      ret : (z : Y) → g (f z) ≡ z
      ret (P.inl tt) = refl
      ret (P.inr tt) = refl
      ret (P.push z i) k = P.push (Iso.ret j z k) i

      D : Y → Type₀
      D y = f y ≡ north
      Z = P.PushoutΣ t t D
      e : fiber f north ≃ Z
      e = P.ΣPushout≃PushoutΣ t t D

      abstract
        prop : isProp Z
        prop x y = sym (secEq e x)
          ∙ cong (fst e) (isContr→isProp (equiv-proof (snd (isoToEquiv (iso f g sec ret))) north) _ _)
          ∙ secEq e y

      forget : A.Full → Z
      forget (P.inl p) = P.inl p
      forget (P.inr yp) = P.inr (tt , snd yp)
      forget (P.push a i) = P.push a i

    module _ {B : Type₀} (h : A.Full → B) (d : A.North → B)
      (p : (y : S₊ 2) (u : A.North) → h (P.inr (y , u)) ≡ d u) where
      private
        k : Z → B
        k (P.inl u) = h (P.inl u)
        k (P.inr u) = d (snd u)
        k (P.push a i) = (cong h (P.push a) ∙ p (fst (A.right a)) (snd (A.right a))) i
        eq : (z : A.Full) → h z ≡ k (forget z)
        eq (P.inl u) = refl
        eq (P.inr (x , u)) = p x u
        eq (P.push a i) j = compPath-filler (cong h (P.push a)) (p (fst (A.right a)) (snd (A.right a))) j i

      abstract
        unique : (z : A.Full) → h z ≡ d refl
        unique z = eq z ∙ cong k (prop (forget z) (P.inr (tt , refl)))

-- A map to ΩS³ that is zero on S² × S³ in the product chart
-- is invisible on seven-spheres. The two lost dimensions in the
-- mapping space give exactly the required connectivity.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lCancel; lUnit; rCancel; assoc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import HopfKernel.AttachmentKernel using (post-injective)
open EightRunAxis using (unique)

u = fst (toSuspPointed (S₊∙ 3))
L = Ω (S₊∙ 3)
Y = typ L
private
  Z : Pointed₀
  Z = Tr.hLevelTrunc 10 (S₊ 3) , Tr.∣ ptSn 3 ∣ₕ
  h : L →∙ Ω Z
  h = cong Tr.∣_∣ₕ , refl
  target = typ (Ω Z)
  abstract
    conn : isConnectedFun 9 (fst h)
    conn = isConnectedCong 9 Tr.∣_∣ₕ (elim.isConnectedPrecompose Tr.∣_∣ₕ 10
      (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl))
    small : isOfHLevel 7 (S₊∙ 2 →∙ Ω Z)
    small = isOfHLevelRetractFromIso 7 (IsoSphereMapΩ {A = Ω Z} 2)
      (isOfHLevelPath' 7 (isOfHLevelPath' 8 (isOfHLevelPath' 9 (Tr.isOfHLevelTrunc 10) _ _) _ _) _ _)

    out : (b : S₊ 7 → Y) → ((x : S₊ 7) → fst h (b x) ≡ refl) →
      T.∥ b ≡ (λ _ → refl) ∥₁
    out b p = Tr.rec T.squash₁ (λ e → T.map (cong fst)
      (Iso.fun (ST.PathIdTrunc₀Iso {a = b , e} {b = const∙ (S₊∙ 7) L})
        (post-injective 6 h conn ST.∣ b , e ∣₂
          (cong ST.∣_∣₂ (constantPointed≡ (h ∘∙ (b , e)) (funExt p))))))
      (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedSubtr 3 1 (sphereConnected 3)) _ _)
        (b (ptSn 7)) refl))

    equal : (a b : target) → sym a ∙ b ≡ refl → b ≡ a
    equal a b p = lUnit _ ∙ cong (_∙ b) (sym (rCancel a)) ∙ sym (assoc _ _ _)
      ∙ cong (a ∙_) p ∙ sym (Cubical.Foundations.GroupoidLaws.rUnit _)

module With (f : A.Full → Y)
  (on : (x : S₊ 2) (z : S₊ 3) → f (P.inr (x , u z)) ≡ refl) where
  private
    g = fst h ∘ f
    v : S₊ 2 → A.North → target
    v x p = g (P.inr (x , p))
    a = v (ptSn 2)
    b : A.North → S₊∙ 2 →∙ Ω Z
    b p = (λ x → sym (a p) ∙ v x p) , lCancel _
    test : (p : A.North) → Type₀
    test p = b p ≡ const∙ _ _
    low : (z : S₊ 3) → test (u z)
    low z = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x → cong (sym (a (u z)) ∙_) (cong (fst h)
        (on x z ∙ sym (on (ptSn 2) z))) ∙ lCancel _)

    abstract
      all : (p : A.North) → test p
      all = Iso.inv (elim.isIsoPrecompose u 6
        (λ p → test p , isOfHLevelPath' 6 small _ _) (isConnectedσ 2 (sphereConnected 3))) low
      reduce : (z : A.Full) → g z ≡ refl
      reduce z = unique g a (λ x p → equal _ _ (cong (λ t → fst t x) (all p))) z
        ∙ cong a (sym (snd (toSuspPointed (S₊∙ 3)))) ∙ cong (fst h) (on (ptSn 2) (ptSn 3))

  abstract
    zero : (y : S₊ 7 → A.Full) → T.∥ f ∘ y ≡ (λ _ → refl) ∥₁
    zero y = out (f ∘ y) (reduce ∘ y)
module Along (f : A.Full → Y)
  (on : (x : S₊ 2) (z : S₊ 3) → f (P.inr (x , u z)) ≡ f (P.inr (ptSn 2 , u z)))
  (base : f (P.inr (ptSn 2 , refl)) ≡ refl) where
  private
    g = fst h ∘ f
    v : S₊ 2 → A.North → target
    v x p = g (P.inr (x , p))
    a = v (ptSn 2)
    b : A.North → S₊∙ 2 →∙ Ω Z
    b p = (λ x → sym (a p) ∙ v x p) , lCancel _
    test : (p : A.North) → Type₀
    test p = b p ≡ const∙ _ _
    low : (z : S₊ 3) → test (u z)
    low z = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x → cong (sym (a (u z)) ∙_) (cong (fst h)
        (on x z)) ∙ lCancel _)

    abstract
      all : (p : A.North) → test p
      all = Iso.inv (elim.isIsoPrecompose u 6
        (λ p → test p , isOfHLevelPath' 6 small _ _) (isConnectedσ 2 (sphereConnected 3))) low
      reduce : (z : A.Full) → g z ≡ refl
      reduce z = unique g a (λ x p → equal _ _ (cong (λ t → fst t x) (all p))) z
        ∙ cong (fst h) base

  abstract
    zero : (y : S₊ 7 → A.Full) → T.∥ f ∘ y ≡ (λ _ → refl) ∥₁
    zero y = out (f ∘ y) (reduce ∘ y)
