{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreConeExcision where

-- A detector on a fibre can see past an attaching map without
-- lifting arbitrary kernel classes to the attaching sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevel)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.WedgeConnectivity using (module WedgeConnectivity)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; isSurjective)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)

-- The Blakers–Massey kernel calculation for an arbitrary pointed
-- attaching map in the range of surjectivity of the gap map.
module Attachment (n a b : ℕ) (range : a + b ≡ suc n + 1)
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

    onto : isSurjective (π'∘∙Hom n gap)
    onto = post-surjective n gap (subst (λ k → isConnectedFun k (fst gap)) range
      (isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv reverse) _)
        BM.isConnected-toPullback))

    agrees : (x : π' (suc n) A) →
      fst (L.fib→A n) (fst (π'∘∙Hom n gap) x) ≡ fst (π'∘∙Hom n h) x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
      (sym (∘∙-assoc (fst , refl) gap g) ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit (snd h)))))

  abstract
    kernel : (x : π' (suc n) Z) → isInKer (π'∘∙Hom n j) x → isInIm (π'∘∙Hom n h) x
    kernel x p = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (w , e) → w , sym (agrees w) ∙ cong (fst (L.fib→A n)) e ∙ t })
      (onto v) }) (L.Ker-A→B⊂Im-fib→A n x p)

module Axis (n a b : ℕ) (range : a + b ≡ suc n + 1)
    {A X Z : Pointed₀} {B : Type₀} (p : typ X → B)
    (cA : isConnected (suc a) (typ A))
    (cΩ : isConnected (suc b) (p (pt X) ≡ p (pt X))) where

  base = p (pt X)
  F : Pointed₀
  F = fiber p base , (pt X , refl)

  module With (f : A →∙ F) (r : F →∙ Z)
      (quiet : (u : base ≡ base) → fst r (pt X , u) ≡ pt Z)
      (crf : isConnectedFun (suc b) (fst (r ∘∙ f))) where

    module Target = Attachment n a b range cA (r ∘∙ f) crf
    open Target using (Y; j)
    private
      level = suc n + 1
      truncated = Tr.hLevelTrunc∙ (suc level) Y
      truncate : Y →∙ truncated
      truncate = Tr.∣_∣ₕ , refl
      test = truncate ∘∙ (j ∘∙ r)
      k = pt truncated
      out = fst test

      -- Null on both axes. Adjust the loop-axis homotopy by a
      -- constant loop so that it agrees at the common base point.
      run : typ F → base ≡ base → typ truncated
      run (x , t) u = out (x , t ∙ u)
      left : (x : typ A) → run (fst f x) refl ≡ k
      left x = cong (λ t → out (fst (fst f x) , t)) (sym (rUnit (snd (fst f x))))
        ∙ cong (fst truncate) (sym (P.push x))
      right : (u : base ≡ base) → run (fst f (pt A)) u ≡ k
      right u = cong (λ v → run v u) (snd f)
        ∙ cong (fst (truncate ∘∙ j)) (quiet (refl ∙ u)) ∙ snd (truncate ∘∙ j)
      adjusted : (u : base ≡ base) → run (fst f (pt A)) u ≡ k
      adjusted u = right u ∙ sym (right refl) ∙ left (pt A)

      module Product = WedgeConnectivity a b A cA ((base ≡ base) , refl) cΩ
        (λ x u → (run (fst f x) u ≡ k) , subst (λ m → isOfHLevel m (run (fst f x) u ≡ k))
          (sym range) (Tr.isOfHLevelTrunc (suc level) _ _))
        left adjusted (sym (compPathl-cancel (right refl) (left (pt A))))

      all-paths : (x : typ A) (u : p (fst (fst f x)) ≡ base) → out (fst (fst f x) , u) ≡ k
      all-paths x u = cong (λ t → out (fst (fst f x) , t)) (sym (compPathl-cancel (snd (fst f x)) u))
        ∙ Product.extension x (sym (snd (fst f x)) ∙ u)

      Bundle = Σ[ y ∈ B ] ((y ≡ base) → typ truncated)
      on-X : typ X → Bundle
      on-X x = p x , λ u → out (x , u)
      origin : B → Bundle
      origin y = y , λ _ → k
      seam : (x : typ A) → origin base ≡ on-X (fst (fst f x))
      seam x = cong origin (sym (snd (fst f x)))
        ∙ cong (p (fst (fst f x)) ,_) (sym (funExt (all-paths x)))

      abstract
        reflects : (y : π' (suc n) Y) → isInKer (π'∘∙Hom n truncate) y → y ≡ 1π' (suc n)
        reflects = post-injective n truncate
          (subst (λ m → isConnectedFun m (fst truncate)) (sym (+-suc (suc n) 1))
            (elim.isConnectedPrecompose (fst truncate) (suc level)
              (λ P → Tr.elim (λ x → P x .snd) , λ _ → refl)))

    module Along (attach : typ A → typ X) (over : (x : typ A) → fst (fst f x) ≡ attach x) where
      cone : Pointed₀
      cone = P.cofib attach , P.inr (pt X)
      include : X →∙ cone
      include = P.inr , refl

      private
        extension : typ cone → Bundle
        extension (P.inl tt) = origin base
        extension (P.inr x) = on-X x
        extension (P.push x i) = (seam x ∙ cong on-X (over x)) i

        Quiet : Bundle → Type₀
        Quiet (y , g) = (u : y ≡ base) → g u ≡ k

        vanishes : (y : typ F) → P.inr (fst y) ≡ pt cone → out y ≡ k
        vanishes (x , u) e = subst Quiet (sym (cong extension e))
          (λ t → cong (fst (truncate ∘∙ j)) (quiet t) ∙ snd (truncate ∘∙ j)) u

        project : F →∙ X
        project = fst , refl
        proj = π'∘∙Hom n project
        into = π'∘∙Hom n include
        image = π'∘∙Hom n r

        abstract
          zero : (x : π' (suc n) F) → isInKer into (fst proj x) → isInKer (π'∘∙Hom n test) x
          zero = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ g q →
            T.rec (ST.squash₂ _ _) (λ e → cong ST.∣_∣₂ (constantPointed≡ (test ∘∙ g)
              (funExt λ y → vanishes (fst g y) (λ i → fst (e i) y)))) (Iso.fun ST.PathIdTrunc₀Iso q)

          agrees : (x : π' (suc n) F) →
            fst (π'∘∙Hom n truncate) (fst (π'∘∙Hom n j) (fst image x)) ≡ fst (π'∘∙Hom n test) x
          agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
            (cong (truncate ∘∙_) (sym (∘∙-assoc j r g)) ∙ sym (∘∙-assoc truncate (j ∘∙ r) g))

      abstract
        kernel : (x : π' (suc n) F) → isInKer into (fst proj x) →
          isInIm (π'∘∙Hom n (r ∘∙ f)) (fst image x)
        kernel x q = Target.kernel _ (reflects _ (agrees x ∙ zero x q))
