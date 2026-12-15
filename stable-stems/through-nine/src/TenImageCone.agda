{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenImageCone where

open import Cubical.Foundations.Prelude

-- Reduction mod two respects cup products in arbitrary positive degrees.
module Reduction where
  -- Left multiplication by a circle commutes with right multiplication
  -- by a fixed class, including the change of basepoint on loops.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Data.Nat using (ℕ; zero; suc; +-suc; module PlusBis; _+_; isSetℕ; +-assoc; +-comm)
  open import Cubical.HITs.S1 using (base; loop)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.Base
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Homotopy.Loopspace using (Ω→)
  open import HopfInvariantOne.Geometry.EMCircleDetection using (circle-loop)
  open import HopfInvariantOne.Geometry.CircleCupEquivalence using (circle-generator; cup-circle)
  open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; circle-loop-natural)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
  open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; isConnectedKn)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; ⌣ₖ∙; ⌣ₖ∙∙)
  open import StemSeven.CupIteration using (gen; red; link; point)
  open import StemSeven.CupLoopProduct using (loop-filler)
  open import HopfInvariantOne.SteenrodSource.CupArithmetic

  -- Unlike a finite list of cup steps, the two positive degrees are
  -- arbitrary. The moving degree is the path from +' to + in ℕ.
  private
    frame : {Y : I → Type₀} (z : (i : I) → Y i) {v : Y i1}
      (r : v ≡ z i1) (p : z i0 ≡ z i0) (q : v ≡ v)
      → PathP (λ i → z i ≡ z i) p (sym r ∙∙ q ∙∙ r)
      → PathP (λ i → (_▷_ {A = Y} (λ t → z t) (sym r)) i ≡ (_▷_ {A = Y} (λ t → z t) (sym r)) i) p q
    frame z r p q e i j = hcomp (λ k → λ
      { (i = i0) → p j ; (i = i1) → doubleCompPath-filler (sym r) q r (~ k) j }) (e i j)

  module By (d : ℕ) (y : coHomK (suc d)) where
    private
      m = suc d
      b = red d y
      right : (n : ℕ) → EM ℤ/2 m → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (n + m)
      right n b = (λ x → mul n m x b) , mul-zero-left n m b

      a : (n : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (b : EM ℤ/2 m) →
        mul 1 (n + m) x (mul n m y b) ≡ mul (suc n) m (mul 1 n x y) b
      a n x y b = sym (degree-loop _ (+-assoc 1 n m) _)
        ∙ fromPathP (mul-assoc 1 n m x y b)

      loop-right : (n : ℕ) (y : EM ℤ/2 n) (b : EM ℤ/2 m) →
        cup-loop (n + m) (mul n m y b) ≡ fst (Ω→ (right (suc n) b)) (cup-loop n y)
      loop-right n y b = cong circle-loop
        (→∙Homogeneous≡ (isHomogeneousEM (suc (n + m)))
          (funExt λ s → a n (fst circle-generator s) y b))
        ∙ circle-loop-natural (right (suc n) b) (cup-circle n y)

    reduce : (n : ℕ) (s : S₊ (suc n)) →
      PathP (λ i → EM ℤ/2 (PlusBis.+'≡+ (suc n) m i))
        (red (suc (n + d)) (_⌣ₖ_ {n = suc n} {m = m} Tr.∣ s ∣ₕ y))
        (mul (suc n) m (gen n s) b)
    reduce zero base = sym (mul-zero-left 1 m b)
    reduce zero (loop i) j = loop-filler (snd (cup-circle m b)) (cong (red m) (Kn→ΩKn+1 m y))
      (cong (fst (cup-circle m b)) loop) (link d y) j i
    reduce (suc n) north = _▷_ {A = λ i → EM ℤ/2 (PlusBis.+'≡+ (2 + n) m i)} (λ i → 0ₖ _) (sym (mul-zero-left (2 + n) m b))
    reduce (suc n) south = _▷_ {A = λ i → EM ℤ/2 (PlusBis.+'≡+ (2 + n) m i)} (λ i → 0ₖ _) (sym (mul-zero-left (2 + n) m b))
    reduce (suc n) (merid s i) j = frame {Y = λ t → EM ℤ/2 (suc (k t))}
      (λ t → 0ₖ (suc (k t))) (snd (right (2 + n) b))
      (cong (red (2 + (n + d))) (Kn→ΩKn+1 (k i0) a₀))
      (cong (fst (right (2 + n) b)) (cup-loop (suc n) (gen n s)))
      (_◁_▷_ {A = λ t → Path (EM ℤ/2 (suc (k t))) (0ₖ _) (0ₖ _)}
        (link (suc (n + d)) a₀)
        (λ t → cup-loop (k t) (reduce n s t)) (loop-right (suc n) (gen n s) b)) j i
      where
      k = PlusBis.+'≡+ (suc n) m
      a₀ = _⌣ₖ_ {n = suc n} {m = m} Tr.∣ s ∣ₕ y

  -- Restriction first on one sphere, then on the other, detects a
  -- product with trivial axes. This gives reduction of cup products
  -- in every pair of positive degrees.
  open import Cubical.Foundations.Transport using (subst⁻Subst)
  open import Cubical.Foundations.HLevels
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
  import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)

  private
    module Axis (n m : ℕ) (Y : Pointed₀) (hom : isHomogeneous Y)
      (level : isOfHLevel ((2 + m) + (2 + n)) (typ Y))
      (A : Pointed₀) (c : isConnected (2 + m) (typ A))
      (f g : coHomK (suc n) → A →∙ Y) (p : (s : S₊ (suc n)) (a : typ A) →
        fst (f Tr.∣ s ∣ₕ) a ≡ fst (g Tr.∣ s ∣ₕ) a) where

      small : isOfHLevel (3 + n) (A →∙ Y)
      small = isConnected→∙ {A = A} {B = Y} (2 + m) (2 + n) c level

      abstract
        agree : (u : coHomK (suc n)) → f u ≡ g u
        agree = Tr.elim (λ x → isOfHLevelPath (3 + n) small (f x) (g x))
          λ s → →∙Homogeneous≡ hom (funExt (p s))

    abstract
      undo : (i j : ℕ) (p : i ≡ j) (x y : EM ℤ/2 i) (z : EM ℤ/2 j)
        → PathP (λ t → EM ℤ/2 (p t)) x z → z ≡ subst (EM ℤ/2) p y → x ≡ y
      undo i j p x y z r q = sym (subst⁻Subst (EM ℤ/2) p x)
        ∙ cong (subst (EM ℤ/2) (sym p)) (fromPathP r ∙ q) ∙ subst⁻Subst (EM ℤ/2) p y

  module Product (n m : ℕ) where
    private
      i = suc n
      j = suc m
      k = 2 + (n + m)
      Y = EM∙ ℤ/2 k
      X = coHomK-ptd i
      Z = coHomK-ptd j
      cup = Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = i} {m = j}
      a b : typ X → typ Z → typ Y
      a x y = red (suc (n + m)) (_⌣ₖ_ {n = i} {m = j} x y)
      b x y = cup (red n x) (red m y)

      path = PlusBis.+'≡+ i j
      abstract
        on-spheres : (s : S₊ i) (t : S₊ j) → a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ ≡ b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ
        on-spheres s t = undo k (i + j) path (a Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ) (b Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ)
          (mul i j (gen n s) (gen m t)) (By.reduce m Tr.∣ t ∣ₕ n s) (mul-source i j (gen n s) (gen m t))

        r : (x : typ X) → a x (pt Z) ≡ pt Y
        r x = cong (red (suc (n + m))) (snd (⌣ₖ∙ i j x)) ∙ point (suc (n + m))
        r′ : (x : typ X) → b x (pt Z) ≡ pt Y
        r′ x = cong (cup (red n x)) (point m) ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} i j (red n x)
        l : (y : typ Z) → a (pt X) y ≡ pt Y
        l y = cong (red (suc (n + m))) (cong (λ w → fst w y) (snd (⌣ₖ∙∙ i j))) ∙ point (suc (n + m))
        l′ : (y : typ Z) → b (pt X) y ≡ pt Y
        l′ y = cong (λ z → cup z (red m y)) (point n) ∙ Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} i j (red m y)

      abstract
        shift : (e f : ℕ) → 4 + (e + f) ≡ (2 + e) + (2 + f)
        shift e f = sym (cong (2 +_) (+-suc e (suc f) ∙ cong suc (+-suc e f)))
      module L = Axis n m Y (isHomogeneousEM k)
        (subst {x = 2 + k} (λ d → isOfHLevel d (typ Y)) (cong (4 +_) (+-comm n m) ∙ shift m n) (hLevelEM ℤ/2 k))
        (S₊∙ j) (sphereConnected j)
        (λ x → (λ t → a x Tr.∣ t ∣ₕ) , r x) (λ x → (λ t → b x Tr.∣ t ∣ₕ) , r′ x) on-spheres
      abstract
        partial : (t : S₊ j) (x : typ X) → a x Tr.∣ t ∣ₕ ≡ b x Tr.∣ t ∣ₕ
        partial t x l = fst (L.agree x l) t
      module R = Axis m n Y (isHomogeneousEM k)
        (subst {x = 2 + k} (λ d → isOfHLevel d (typ Y)) (shift n m) (hLevelEM ℤ/2 k))
        X (isConnectedKn n) (λ y → (λ x → a x y) , l y) (λ y → (λ x → b x y) , l′ y)
        partial

    abstract
      compare : (x : coHomK (suc n)) (y : coHomK (suc m)) →
        red (suc (n + m)) (_⌣ₖ_ {n = i} {m = j} x y) ≡ Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = i} {m = j} (red n x) (red m y)
      compare x y l = fst (R.agree y l) x

-- The two-cell cone forces Sq¹⁰ = Sq²Sq⁸ + Sq⁹Sq¹ to vanish.
-- Adapted from StemSeven.SixCupTest using Reduction.Product.
private
  module ConeGap where
    -- The intermediate cohomology groups needed for Sq² Sq⁸ vanish.
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Homotopy.EilenbergMacLane.Base
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim

    module On (f : S₊ 19 → S₊ 10) where
      C = P.cofib f

      private
        abstract
          null : (n : ℕ) → isConnected 12 (EM ℤ/2 n) → isOfHLevel 21 (EM ℤ/2 n) →
            (u : coHom n ℤ/2 C) → u ≡ 0ₕ n
          null n c l = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
            T.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (funExt (go v p)))
              (Dim.sphere 10 (λ x → v (P.inr x) ≡ 0ₖ n)
                (λ x → isConnectedPath 11 c _ _))
            where
            go : (v : C → EM ℤ/2 n) → ((x : S₊ 10) → v (P.inr x) ≡ 0ₖ n) →
              (y : C) → v y ≡ 0ₖ n
            go v p = h
              where
              w : S₊ 19 → v (P.inl tt) ≡ 0ₖ n
              w x = cong v (P.push x) ∙ p (f x)
              r : (x : S₊ 19) → w (ptSn 19) ≡ w x
              r x = cong (Tr.rec (isOfHLevelPath' 20 l _ _) w)
                (isContr→isProp (sphereConnected 19) Tr.∣ ptSn 19 ∣ₕ Tr.∣ x ∣ₕ)
              h : (y : C) → v y ≡ 0ₖ n
              h (P.inl _) = w (ptSn 19)
              h (P.inr x) = p x
              h (P.push x i) = (_◁_ {A = λ j → v (P.push x j) ≡ 0ₖ n} (r x)
                (λ j → compPath-filler' (cong v (P.push x)) (p (f x)) (~ j))) i

      abstract
        eleven : (u : coHom 11 ℤ/2 C) → u ≡ 0ₕ 11
        eleven = null 11 (isConnectedEM {G' = ℤ/2} 11) (isOfHLevelPlus 8 (hLevelEM ℤ/2 11))
        eighteen : (u : coHom 18 ℤ/2 C) → u ≡ 0ₕ 18
        eighteen = null 18 (isConnectedSubtr 12 7 (isConnectedEM {G' = ℤ/2} 18))
          (isOfHLevelPlus 1 (hLevelEM ℤ/2 18))

private
  module ConeSquare where
    -- Sq² Sq⁸ = Sq⁹ Sq¹ + Sq¹⁰ forces the mod-two cup square
    -- of any degree-ten class on a (10,20)-cone to vanish.
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Nat.Order using (≤-refl)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
    open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
    open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)
    open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
    import HopfInvariantOne.SteenrodSource.TotalSquares as Sq
    import HopfInvariantOne.SteenrodSource.TotalAdem as Adem

    private
      module Universal (G : Cubical.Algebra.AbGroup.Base.AbGroup ℓ-zero) (q : SquareAction G) where
        open SquareAction q
        open AbGroupStr (snd G)
        open IsGroupHom
        abstract
          obstruction : (x : fst G) → fst (Sq 1) x ≡ 0g → fst (Sq 8) x ≡ 0g →
            fst (Sq 10) x ≡ 0g
          obstruction x a b = sym
            (adem 2 8 tt x ∙ cong₂ _+_ (cong (fst (Sq 9)) a ∙ pres1 (snd (Sq 9)))
              (+IdR _ ∙ cong (fst (Sq 10)) (Sq-zero x)) ∙ +IdL _)
            ∙ cong (fst (Sq 2)) b ∙ pres1 (snd (Sq 2))

    module On (f : S₊ 19 → S₊ 10) where
      open ConeGap.On f
      private
        module T = Sq.Construction C
        module A = Adem.Construction C
        module U = Universal T.total A.action

      abstract
        zero : (u : coHom 10 ℤ/2 C) → _⌣_ {G'' = ℤ/2Ring} u u ≡ 0ₕ 20
        zero u = T.ι-injective 20
          (sym (T.Sq-below 10 10 ≤-refl u ∙ cong (T.ι 20) (SqH-top 10 ≤-refl u))
            ∙ U.obstruction (T.ι 10 u)
              (T.Sq-below 10 1 (9 , refl) u ∙ cong (T.ι 11) (eleven _) ∙ T.ι-zero 11)
              (T.Sq-below 10 8 (2 , refl) u ∙ cong (T.ι 18) (eighteen _) ∙ T.ι-zero 18)
            ∙ sym (T.ι-zero 20))

private
  module Beta where
    -- The top integral generator detects every coefficient operation
    -- of degree twenty on the cone. The codomain need only be sufficiently
    -- connected. It is not necessary to choose an orientation on its sphere.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int using (pos)
    open import Cubical.Data.Nat using (isSetℕ)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Susp using (north; south; merid)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.HopfInvariant.Base
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.RingStructure.CupProduct
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    import StemSeven.TopQuotient as Q
    open import StemSeven.CellCollapse using (collapse)

    module For (f : S₊∙ 19 →∙ S₊∙ 10) where
      C = P.cofib (fst f)
      α = Hopfα 8 f
      β = Hopfβ 8 f
      private
        module A = Q.Cell 10 (S₊ 10) (S₊ 19) (fst f) (Dim.sphere 10)
        swap : S₊ 20 → S₊ 20
        swap north = south
        swap south = north
        swap (merid a i) = merid a (~ i)
        involutive : (x : S₊ 20) → swap (swap x) ≡ x
        involutive north = refl
        involutive south = refl
        involutive (merid a i) = refl
        v : C → coHomK 20
        v z = Tr.∣ collapse z ∣ₕ
        rev : A.C → C
        rev (P.inl a) = P.inr a
        rev (P.inr _) = P.inl tt
        rev (P.push a i) = P.push a (~ i)
        eq : (u : A.C) → Tr.∣ swap (A.Q u) ∣ₕ ≡ v (rev u)
        eq (P.inl a) = refl
        eq (P.inr _) = refl
        eq (P.push a i) = refl

      abstract
        orientation : ST.∣ v ∣₂ ≡ β
        orientation = cong ST.∣_∣₂ (funExt λ
          { (P.inl _) → refl
          ; (P.inr _) → λ j → Tr.∣ merid (ptSn 19) (~ j) ∣ₕ
          ; (P.push a i) → λ j → Tr.∣ compPath-filler (merid a) (sym (merid (ptSn 19))) j i ∣ₕ })

        square : HopfInvariant 8 f ≡ pos 1 → α ⌣ α ≡ β
        square p = isoFunInjective (fst (Hopfβ-Iso 8 f)) _ _
          (sym (cong (Iso.fun (fst (Hopfβ-Iso 8 f)))
            (cong (λ k → subst (λ n → coHom n C) k (α ⌣ α))
              (isSetℕ 20 20 _ refl) ∙ transportRefl (α ⌣ α))) ∙ p ∙ sym (Hopfβ↦1 8 f))

        reflect : (Y : Type₀) → isConnected 13 Y → (h : coHomK 20 → Y) (o : Y) →
          ST.map (h ∘_) β ≡ ST.∣ (λ _ → o) ∣₂ →
          T.∥ ((x : S₊ 20) → h Tr.∣ x ∣ₕ ≡ o) ∥₁
        reflect Y c h o p = T.rec T.squash₁ (λ r →
          T.map (λ e x → cong (λ z → h Tr.∣ z ∣ₕ) (sym (involutive x)) ∙ e (swap x))
            (A.In.detect Y c (λ z → h Tr.∣ swap z ∣ₕ) (λ _ → o) (λ z → cong h (eq z) ∙ funExt⁻ r (rev z))))
          (Iso.fun (ST.PathIdTrunc₀Iso {a = h ∘ v} {b = λ _ → o})
            (cong (ST.map (h ∘_)) orientation ∙ p))

-- The integral class on the cone reduces to a class with square zero.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Homotopy.EilenbergMacLane.Base as F

open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Homotopy.Group.Base using (π')
open import StemSeven.CupIteration using (red; nonzero)
open Reduction using (module Product)

private
  low = red 9
  high = red 19

  abstract
    zero : (f : S₊∙ 19 →∙ S₊∙ 10) (a : coHom 10 (Beta.For.C f)) →
      ST.map (high ∘_) (a ⌣ a) ≡ ST.∣ (λ _ → F.0ₖ 20) ∣₂
    zero f = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (funExt λ x → Product.compare 9 9 (u x) (u x))
      ∙ ConeSquare.On.zero (fst f) ST.∣ low ∘ u ∣₂

    no : (f : S₊∙ 19 →∙ S₊∙ 10) → ¬ HopfInvariant 8 f ≡ pos 1
    no f r = T.rec isProp⊥ (nonzero 19) (Beta.For.reflect f (EM ℤ/2 20)
      (isConnectedSubtr 13 8 (isConnectedEM {G' = ℤ/2} 20)) high (F.0ₖ 20)
      (sym (cong (ST.map (high ∘_)) (Beta.For.square f r)) ∙ zero f (Beta.For.α f)))

abstract
  excludes : (a : π' 19 (S₊∙ 10)) → ¬ fst (GroupHom-HopfInvariant-π' 8) a ≡ pos 1
  excludes = ST.elim (λ _ → isProp→isSet (isProp¬ _)) no
