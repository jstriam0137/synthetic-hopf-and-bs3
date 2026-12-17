{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordDiagonal where

private
  module WordScalars where
    -- An invertible coefficient gives an invertible scalar on all
    -- Eilenberg–Mac Lane spaces and hence in cohomology in every degree.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed using (typ)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Foundations.Equiv
    open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
    open import Cubical.Functions.Embedding using (isEmbedding)
    open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
    open import Cubical.Data.Nat using (ℕ; suc; zero)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr')
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties
      using (EM→ΩEM+1; EM≃ΩEM+1; EM→ΩEM+1-hom; isConnectedEM)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; cong₂+₁; cong₂+₂)

    private
      promote : {X : Type₀} (c : isConnected 2 X) (x : X) (f : X → X) →
        isEquiv (cong {x = x} {y = x} f) → isEquiv f
      promote c x f e = isEmbedding×isSurjection→isEquiv (embedded , onto)
        where
        embedded : isEmbedding f
        embedded u v = Tr.rec (isPropIsEquiv _) (λ p → Tr.rec (isPropIsEquiv _)
          (λ q → subst2 (λ a b → isEquiv (cong {x = a} {y = b} f)) p q e)
          (fst (isConnectedPath 1 c x v))) (fst (isConnectedPath 1 c x u))
        onto : isSurjection f
        onto v = Tr.rec T.squash₁ (λ p → T.∣ x , p ∣₁) (fst (isConnectedPath 1 c (f x) v))

    open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.Data.Nat.Properties using (·-comm)
    open import Cubical.Data.Int.Base using (pos)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import LoopDetection using (Killed)

    module On (A : AbGroup ℓ-zero) where
      G = AbGroup→Group A
      module G = GroupStr (snd G)
      scale : (k n : ℕ) → EM A n → EM A n
      scale zero n x = x
      scale (suc k) n x = _+ₖ_ {G = A} {n} x (scale k n x)

      private
        at-zero : (k : ℕ) (x : fst G) → scale k 0 x ≡ pos (suc k) ℤ[ G ]· x
        at-zero zero x = sym (G.·IdR x)
        at-zero (suc k) x = cong (x G.·_) (at-zero k x)

        iso : (p k : ℕ) → Killed p G → Inverse p (suc k) → isEquiv (scale k 0)
        iso p k h (i , t) = isoToIsEquiv (Cubical.Foundations.Isomorphism.iso
          (scale k 0) (pos i ℤ[ G ]·_)
          (λ x → at-zero k _ ∙ sym (multiply G x (suc k) i)
            ∙ cong (λ j → pos j ℤ[ G ]· x) (·-comm (suc k) i) ∙ multiply G x i (suc k) ∙ t G x (h x))
          (λ x → cong (pos i ℤ[ G ]·_) (at-zero k x) ∙ t G x (h x)))

        unit : (n : ℕ) → _+ₖ_ {G = A} {suc n} (0ₖ _) (0ₖ _) ≡ 0ₖ _
        unit zero = refl
        unit (suc n) = refl

        pair : (n : ℕ) → (p q : typ (Ω (EM∙ A (suc n)))) →
          PathP (λ i → unit n i ≡ unit n i) (cong₂ (_+ₖ_ {G = A} {suc n}) p q) (p ∙ q)
        pair zero p q = cong₂+₁ p q
        pair (suc n) p q = cong₂+₂ n p q

        point : (k n : ℕ) → scale k (suc n) (0ₖ (suc n)) ≡ 0ₖ (suc n)
        point zero n = refl
        point (suc k) n = cong (_+ₖ_ {G = A} {suc n} (0ₖ _)) (point k n) ∙ unit n

        law : (k n : ℕ) (x : EM A n) → PathP (λ i → point k n i ≡ point k n i)
          (cong (scale k (suc n)) (EM→ΩEM+1 n x)) (EM→ΩEM+1 n (scale k n x))
        law zero n x = refl
        law (suc k) n x = compPathP' {B = λ z → z ≡ z} {p = cong (_+ₖ_ {G = A} {suc n} (0ₖ _)) (point k n)} {q = unit n}
          (λ i → cong₂ (_+ₖ_ {G = A} {suc n}) (EM→ΩEM+1 n x) (law k n x i))
          (pair n (EM→ΩEM+1 n x) (EM→ΩEM+1 n (scale k n x)) ▷ sym (EM→ΩEM+1-hom n x _))

      module By (k : ℕ) where
        multiple = scale k
        private
          step : (n : ℕ) (f : EM A (suc n) → EM A (suc n))
            (add : f (0ₖ (suc n)) ≡ 0ₖ (suc n))
            (p : (x : EM A n) → PathP (λ i → add i ≡ add i)
              (cong f (EM→ΩEM+1 n x)) (EM→ΩEM+1 n (multiple n x)))
            → isEquiv (multiple n) → isEquiv f
          step n f add p e = promote (isConnectedSubtr' n 2 (isConnectedEM {G' = A} (suc n))) (0ₖ {G = A} (suc n)) f
            (rCancelIsEquiv (cong f) (EM→ΩEM+1 {G = A} n)
              (transport (λ i → isEquiv {A = EM A n} {B = add (~ i) ≡ add (~ i)}
                (λ x → p x (~ i))) (snd (compEquiv (multiple n , e) (EM≃ΩEM+1 {G = A} n))))
              (snd (EM≃ΩEM+1 {G = A} n)))

          raise : (n : ℕ) → isEquiv (multiple n) → isEquiv (multiple (suc n))
          raise n = step n (multiple (suc n)) (point k n) (law k n)

        abstract
          lift : (n : ℕ) → isEquiv (multiple 0) → isEquiv (multiple n)
          lift zero h = h
          lift (suc n) h = raise n (lift n h)

          on-classes : (n : ℕ) (X : Type₀) → isEquiv (multiple 0) →
            isEquiv (ST.map (λ (f : X → EM A n) (x : X) → multiple n (f x)))
          on-classes n X h = isoToIsEquiv (ST.setTruncIso e)
            where
            eq : EM A n ≃ EM A n
            eq = multiple n , lift n h
            e : Iso (X → EM A n) (X → EM A n)
            Iso.fun e f x = multiple n (f x)
            Iso.inv e f x = invEq eq (f x)
            Iso.sec e f = funExt λ x → secEq eq (f x)
            Iso.ret e f = funExt λ x → retEq eq (f x)
        classes : (n : ℕ) (X : Type₀) (p : ℕ) → Killed p G → Inverse p (suc k) →
          isEquiv (ST.map (λ (f : X → EM A n) (x : X) → multiple n (f x)))
        classes n X p h t = on-classes n X (iso p k h t)

private
  module WordExtension where
    -- Restrict extension of a product to the diagonal. Its second
    -- factor may be any integral class of positive degree.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-suc)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; ptSn)
    open import Cubical.HITs.Susp using (north; south; merid; toSusp)
    import Cubical.HITs.Truncation as T
    open import Cubical.Homotopy.Connected using (module elim; isConnectedFun; isConnected)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties
      using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
    open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
    open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
    open import Cubical.Homotopy.Loopspace using (Ω)
    import SuspensionRestriction as R

    module On (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l))))
      (c : isConnected 3 (typ (Ω (S₊∙ (3 + l))))) (A : AbGroup ℓ-zero) where
      d = 2 + l
      X = S₊∙ d
      U = typ (Ω (S₊∙ (suc d)))
      open R.On X U c using (module Extend)
      module Constant (n : ℕ) where
        private
          module E = Extend A n
          e = Iso-EM-ΩEM+1 {G = A} n

          collapse : (a : EM A n) (x : S₊ (suc d)) → E.read (λ _ → a) x ≡ 0ₖ {G = A} (suc n)
          collapse a north = refl
          collapse a south = sym (Iso.fun e a)
          collapse a (merid x i) j = Iso.fun e a (i ∧ ~ j)

        abstract
          constant : (a : EM A n) (w : U) → E.extend (λ _ → a) w ≡ a
          constant a w = cong (Iso.inv e)
            (cong (_∙ Iso.fun e a) (λ i j → collapse a (w j) i) ∙ sym (lUnit _)) ∙ Iso.ret e a

      module Product (k : ℕ)
        (u : U → coHomK d) (at-unit : (x : S₊ d) → u (toSusp X x) ≡ T.∣ x ∣ₕ)
        (pair : coHomK d → coHomK (2 + k) → coHomK (d + (2 + k)))
        (nil : (x : coHomK d) → pair x (pt (coHomK-ptd (2 + k))) ≡ pt (coHomK-ptd (d + (2 + k))))
        (f : coHomK-ptd (d + (2 + k)) →∙ EM∙ A (d + (2 + k))) where
        private
          n = 2 + k
          m = d + n
          module E = Extend A m
          Z = coHomK-ptd n
          Y = EM∙ A m
          σ = toSusp X
          below : isProp (Z →∙ EM∙ A (suc k))
          below r s = →∙Homogeneous≡ (isHomogeneousEM {G = A} (suc k)) (funExt λ x →
              cong (T.rec (hLevelEM A (suc k)) (fst r)) (isContr→isProp (isConnectedKn (suc k)) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
            ∙ snd r ∙ sym (snd s)
            ∙ cong (T.rec (hLevelEM A (suc k)) (fst s)) (isContr→isProp (isConnectedKn (suc k)) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

          raise : (r : ℕ) → isOfHLevel (suc r) (Z →∙ EM∙ A (r + suc k))
          raise zero = below
          raise (suc r) = isOfHLevel→∙EM (r + suc k) r (raise r)

          level : isOfHLevel (2 + d) (Z →∙ Y)
          level = subst (λ q → isOfHLevel (2 + d) (Z →∙ EM∙ A q)) (sym (+-suc d (suc k))) (raise (suc d))

          multiply : coHomK d → Z →∙ Y
          fst (multiply x) z = fst f (pair x z)
          snd (multiply x) = cong (fst f) (nil x) ∙ snd f

          left right : U → Z →∙ Y
          fst (left w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
          snd (left w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
            ∙ Constant.constant m (pt Y) w
          right w = multiply (u w)

          abstract
            agree : left ≡ right
            agree = isoFunInjective (elim.isIsoPrecompose σ (2 + d) (λ _ → (Z →∙ Y) , level)
              letters) left right
              (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} m)
                (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
                ∙ cong multiply (sym (at-unit x)))

        mixed : (a : U → coHomK n) →
          (λ w → E.extend (λ x → fst f (pair T.∣ x ∣ₕ (a w))) w)
            ≡ (λ w → fst f (pair (u w) (a w)))
        mixed a = funExt λ w → cong (λ g → fst (g w) (a w)) agree

-- A product by the linear word class induces a diagonal equivalence
-- whenever its coefficient is a unit modulo the exponent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSusp)
open import Cubical.Homotopy.Connected using (isConnectedFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ)
open import CohomologyCoordinates using (Coordinates; realize; module With)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemSeven.JamesPowers using (mul; mulK; represented)
import CoefficientShift as Shift
import WordRange

module On (l : ℕ) (letters : isConnectedFun (4 + l) (toSusp (S₊∙ (2 + l))))
  (A : AbGroup ℓ-zero) where
  open WordRange.On l letters using (d; c; X; U)
  module Range = WordRange.On.At l letters A
  module E = WordExtension.On l letters c A
  module M = WordScalars.On A

  module At (k : ℕ) (u : U → coHomK d)
    (letter : (x : S₊ d) → u (toSusp X x) ≡ Tr.∣ x ∣ₕ)
    (pair : coHomK d → coHomK (2 + k) → coHomK (d + (2 + k)))
    (nil : (x : coHomK d) → pair x (pt (coHomK-ptd (2 + k))) ≡ pt (coHomK-ptd (d + (2 + k))))
    (e : coHomK-ptd (2 + k) ≃∙ (X →∙ coHomK-ptd (d + (2 + k)) ∙))
    (align : (x : S₊ d) (y : coHomK (2 + k)) → fst (fst (fst e) y) x ≡ pair Tr.∣ x ∣ₕ y)
    (a : U → coHomK (2 + k)) (v : U → coHomK (d + (2 + k)))
    (source : Coordinates (2 + k) a (EM∙ A (2 + k)))
    (target : Coordinates (d + (2 + k)) v (EM∙ A (d + (2 + k)))) where

    private
      n = 2 + k
      m = d + n
      Z = coHomK-ptd m
      Y = EM∙ A m
      col = Range.R.At.col m
      input : (Z →∙ Y) ≃ ST.∥ (U → X →∙ Y) ∥₂
      input = compEquiv (Shift.On.shift d k A e , Shift.On.shifts d k A e)
        (realize n a (X →∙ Y ∙) , subst (Coordinates n a) (sym (With.sphere A d n)) source)

      scalar : (j : ℕ) (f : Z →∙ Y) (x : coHomK m) → fst f (mulK (suc j) x) ≡ M.scale j m (fst f x)
      scalar zero f x = cong (fst f) (rUnitₖ m x)
      scalar (suc j) f x = With.At.add A (suc (l + n)) f x (mulK (suc j) x)
        ∙ cong (_+ₖ_ {G = A} {m} (fst f x)) (scalar j f x)

      square : (j : ℕ) → ST.∣ (λ w → pair (u w) (a w)) ∣₂ ≡ mul (suc j) ST.∣ v ∣₂ →
        (f : Z →∙ Y) → col (fst input f) ≡ ST.∣ (λ w → M.scale j m (fst f (v w))) ∣₂
      square j p f = cong ST.∣_∣₂
        (funExt λ w → cong (λ g → Range.R.E.Extend.extend A m g w)
          (funExt λ x → cong (fst f) (align x (a w))))
        ∙ cong ST.∣_∣₂ (E.Product.mixed k u letter pair nil f a)
        ∙ cong (ST.map (fst f ∘_)) (p ∙ represented m (suc j) v)
        ∙ cong ST.∣_∣₂ (funExt λ w → scalar j f (v w))

    abstract
      column : (j p : ℕ) → Killed p (AbGroup→Group A) → Inverse p (suc j) →
        ST.∣ (λ w → pair (u w) (a w)) ∣₂ ≡ mul (suc j) ST.∣ v ∣₂ →
        isEquiv (Range.R.H.C.H (suc m))
      column j p h t relation = Range.R.step (suc (l + n))
        (rCancelIsEquiv col (fst input) (subst isEquiv (sym (funExt (square j relation)))
          (snd (compEquiv (realize m v Y , target) (_ , M.By.classes j m U p h t)))) (snd input))
