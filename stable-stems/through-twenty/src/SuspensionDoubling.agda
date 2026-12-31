{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspensionDoubling where

-- The pinch doubling of a suspension. Its action on spherical
-- classes is doubling throughout the surjective Freudenthal range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; isoToIsEquiv)
open import Cubical.Foundations.Equiv using (invEq; secEq; isEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_; _∸_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-∸-≤)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; ·Susp; toSusp; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isHomogeneousEM; EM≃ΩEM+1; EM→ΩEM+1-hom; EM→ΩEM+1-0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)

private
  difference : (m k : ℕ) → ((m + k) ∸ m) ≡ k
  difference zero k = refl
  difference (suc m) k = difference m k

module At (X : Pointed₀) where
  S = Susp∙ (typ X)
  double = ·Susp X (idfun∙ S) (idfun∙ S)

  module Stable (m : ℕ) (c : isConnected (2 + m) (typ X)) where
    bound = suc m + suc m
    connected : (n k : ℕ) → suc n + k ≤ bound → isConnectedFun k (suspMap {A = X} n)
    connected n k h = transport (λ i → isConnectedFun k (Ωσ→suspMap {A = X} n i))
      (subst (λ j → isConnectedFun j (suspMapΩ {A = X} (suc n))) (difference (suc n) k)
        (isConnectedFun≤ _ _ _ (≤-∸-≤ _ _ (suc n) h) (suspMapΩ-connected m (suc n) c)))

    onto : (n : ℕ) → suc n + 1 ≤ bound → isSurjective (suspMapπ'Hom {A = X} n)
    onto n h = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
        (isConnectedSuc→isSurjection (connected n 1 h) f)

    stable : (n : ℕ) → suc n + 2 ≤ bound → GroupEquiv (π'Gr n X) (π'Gr (suc n) S)
    stable n h = (fst (suspMapπ'Hom n) , subst isEquiv same (isoToIsEquiv e)) , snd (suspMapπ'Hom n)
      where
      e = compIso setTruncTrunc2Iso (compIso (connectedTruncIso 2 (suspMap n) (connected n 2 h))
        (invIso setTruncTrunc2Iso))
      same : Iso.fun e ≡ fst (suspMapπ'Hom n)
      same = funExt (ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl))

  module Along (n : ℕ) (g : S₊∙ (suc n) →∙ X) where
    s : S₊∙ (suc (suc n)) →∙ S
    s = suspFun (fst g) , refl
    normalize : s ≡ suspMap n g
    fst (normalize k) north = north
    fst (normalize k) south = merid (pt X) (~ k)
    fst (normalize k) (merid a i) = compPath-filler (merid (fst g a)) (sym (merid (pt X))) k i
    snd (normalize k) = refl

    private
      line : (x : S₊ (suc n)) → cong (fst s) (toSusp (S₊∙ (suc n)) x) ≡ toSusp X (fst g x)
      line x = cong-∙ (fst s) (merid x) (sym (merid (pt (S₊∙ (suc n)))))
        ∙ cong (λ z → merid (fst g x) ∙ sym (merid z)) (snd g)
      move : (x : S₊ (suc n)) → fst (Ω→ (idfun∙ S)) (toSusp X (fst g x))
        ≡ fst (Ω→ s) (toSusp (S₊∙ (suc n)) x)
      move x = cong (λ p → refl ∙∙ p ∙∙ refl) (sym (line x))

      pinch : ((λ x → fst double (fst s x)) , refl) ≡ ∙Π s s
      fst (pinch k) north = north
      fst (pinch k) south = north
      fst (pinch k) (merid x i) = cong₂ _∙_ (move x) (move x) k i
      snd (pinch k) = refl

    natural : double ∘∙ s ≡ ∙Π s s
    fst (natural i) = fst (pinch i)
    snd (natural i) = lUnit refl (~ i)

    action : double ∘∙ suspMap n g ≡ ∙Π (suspMap n g) (suspMap n g)
    action = cong (double ∘∙_) (sym normalize) ∙ natural ∙ cong₂ ∙Π normalize normalize

  Twice : {G : Group₀} → GroupHom G G → Type₀
  Twice {G} h = (x : fst G) → fst h x ≡ GroupStr._·_ (snd G) x x

  on-spheres : (n : ℕ) → isSurjective (suspMapπ'Hom {A = X} n) → Twice (π'∘∙Hom (suc n) double)
  on-spheres n onto x = T.rec (ST.squash₂ _ _) (λ { (y , p) → subst
    (λ z → fst (π'∘∙Hom (suc n) double) z ≡ ·π' (suc n) z z) p (on-image y) }) (onto x)
    where
    on-image : (y : π' (suc n) X) → fst (π'∘∙Hom (suc n) double) (suspMapπ' n y)
      ≡ ·π' (suc n) (suspMapπ' n y) (suspMapπ' n y)
    on-image = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ g → cong ST.∣_∣₂ (Along.action n g))

  on-loops : (n : ℕ) → isSurjective (suspMapπ'Hom {A = X} n) → Twice (πHom (suc n) double)
  on-loops n h = transport (λ i → Twice (GroupHomπ≅π'PathP-hom (suc n) double (~ i))) (on-spheres n h)

  -- In characteristic two, the very same map kills reduced cohomology.
  module Binary (n : ℕ) where
    private
      d = suc n
      K = EM∙ ℤ/2 d

      square : (p : pt K ≡ pt K) → p ∙ p ≡ refl
      square p = cong₂ _∙_ (sym (secEq e p)) (sym (secEq e p))
        ∙ sym (EM→ΩEM+1-hom n x x) ∙ cong (fst e) (+ₖ≡id-ℤ/2 n x) ∙ EM→ΩEM+1-0ₖ n
        where
        e = EM≃ΩEM+1 {G = ℤ/2} n
        x = invEq e p

      folded : (h : S →∙ K) → h ∘∙ double ≡ const∙ S K
      folded h = →∙Homogeneous≡ (isHomogeneousEM d) (contract ∙ cong (λ z _ → z) (snd h))
        where
        at-north : (p : fst h north ≡ fst h north) → p ∙ p ≡ refl
        at-north = subst (λ y → (p : y ≡ y) → p ∙ p ≡ refl) (sym (snd h)) square

        contract : fst (h ∘∙ double) ≡ (λ _ → fst h north)
        contract i north = fst h north
        contract i south = fst h north
        contract i (merid a j) = (cong-∙ (fst h) p p ∙ at-north (cong (fst h) p)) i j
          where p = fst (Ω→ (idfun∙ S)) (toSusp X a)

    zero-mod-two : (x : coHomRed d ℤ/2 S) → coHomFun∙ d double x ≡ 0ₕ∙ d
    zero-mod-two = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ h → cong ST.∣_∣₂ (folded h))
