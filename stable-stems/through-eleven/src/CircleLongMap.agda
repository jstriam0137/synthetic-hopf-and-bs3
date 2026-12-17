{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleLongMap where

private
  module CircleLongTest where
    -- The degrees 3, 5 and 7 control the obstruction calculation.
    -- Use both cells of the last pair for tests in degree thirteen.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.EnhancedChain using (Enhanced)
    import StemSeven.MiddleDegree as Middle
    import StemSeven.JamesNine as Nine
    open import StemSeven.TorsionTransfer using (inverse)
    open import SevenIncidence using (Long)
    open import CellObstruction

    open import TripleSphereFibre using (X; Y)
    open import TripleSphereExact using (nine; up)
    open import TripleSphereAction using (post)
    import TripleSpherePeriods
    open TripleSpherePeriods hiding (X₈; X₁₂)
    open import Cubical.Homotopy.Connected
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (ptSn; sphereConnected)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.HLevels using (isOfHLevelPath'; isOfHLevelPlus)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
    open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
    open import StemSeven.ProjectiveExtension using (L)
    open import StemSeven.MooreJamesCell using (R; b)
    open import TorusSmallRestriction using (BT)
    open import Cubical.HITs.Sn using (sphereElim)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim

    abstract
      Y₁₂ : Period 9 12 Y
      Y₁₂ = up 9 5 12 (nine 17 (post 7 2) (post 8 1))

    module On (c : Long) where
      open Long c using (e; a₁₁; a₁₂; a₁₃)
      open Enhanced e
      X₅ = P.cofib a₄
      X₈ = P.cofib a₇
      X₁₀ = P.cofib a₉
      X₁₂ = P.cofib a₁₁
      X₁₃ = P.cofib a₁₂
      X₁₄ = P.cofib a₁₃
      include : X₅ → X₁₄
      include x = P.inr (P.inr (P.inr (P.inr (P.inr (P.inr (P.inr (P.inr (P.inr x))))))))

      private
        module D = Middle.On t r₆ e₆ r₈ e₈

        abstract
          start : (v : S₊∙ 5 →∙ Y) → Extend a₅ (fst v ∘ collapse)
          start v = T.rec T.squash₁ (λ { (p , d) →
            attach a₅ (fst v ∘ collapse) (Incidence.kill 4 (D.u , p) 3 d v (Y₄ _)) }) D.degree₃

          middle : (h : X₈ → typ Y) → T.∥ Σ[ k ∈ (X₁₀ → typ Y) ] ((x : X₈) → k (P.inr (P.inr x)) ≡ h x) ∥₁
          middle h = T.rec T.squash₁ (λ { (p , d) →
            Pair.both {X} 7 a₈ a₉ p 5 9 d (inverse 9 5 2 1 refl) TripleSpherePeriods.X₈ Y₈ h }) (Nine.Final.degree-five t)

          finish : (h : X₁₂ → typ Y) → T.∥ Σ[ k ∈ (X₁₄ → typ Y) ] ((x : X₁₂) → k (P.inr (P.inr x)) ≡ h x) ∥₁
          finish h = T.rec T.squash₁ (λ { (p , d) →
            Pair.both {X} 11 a₁₂ a₁₃ p 7 9 d (inverse 9 7 4 3 refl) TripleSpherePeriods.X₁₂ Y₁₂ h }) (Long.pointed c)

      abstract
        extend : (v : S₊∙ 5 →∙ Y) →
          T.∥ Σ[ k ∈ (X₁₄ → typ Y) ] ((x : X₅) → k (include x) ≡ fst v (collapse x)) ∥₁
        extend v =
          T.rec T.squash₁ (λ { (h₆ , s₆) →
          T.rec T.squash₁ (λ { (h₇ , s₇) →
          T.rec T.squash₁ (λ { (h₈ , s₈) →
          T.rec T.squash₁ (λ { (h₁₀ , s₁₀) →
          T.rec T.squash₁ (λ { (h₁₁ , s₁₁) →
          T.rec T.squash₁ (λ { (h₁₂ , s₁₂) →
          T.map (λ { (h , s) → h , λ x →
            s _ ∙ s₁₂ _ ∙ s₁₁ _ ∙ s₁₀ _ ∙ s₈ _ ∙ s₇ _ ∙ s₆ x })
            (finish h₁₂) })
            (attach a₁₁ h₁₁ (trivial 10 Y₁₀ (h₁₁ ∘ a₁₁))) })
            (attach a₁₀ h₁₀ (trivial 9 Y₉ (h₁₀ ∘ a₁₀))) })
            (middle h₈) })
            (attach a₇ h₇ (trivial 6 Y₆ (h₇ ∘ a₇))) })
            (attach a₆ h₆ (trivial 5 Y₅ (h₆ ∘ a₆))) })
            (start v)

    open import Cubical.Data.Nat using (ℕ; _+_)
    open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
    open import Cubical.Foundations.HLevels using (isOfHLevelPlus')

    module Through (n : ℕ) (bound : n ≤ 9) where
      private
        d = 4 + n
        S = S₊ d
        F : L → Type₀
        F y = pt BT ≡ b y

        abstract
          fibre : (y : L) (u : S → F y) → (s : S) → u s ≡ u (ptSn d)
          fibre y u = sphereElim (3 + n) {A = λ s → u s ≡ u (ptSn d)}
            (λ _ → isOfHLevelPlus' {n = 2 + n} 2 (isOfHLevelPath' 2 (isOfHLevelPath' 3
              (hLevelEM ℤAbGroup 2) _ _) _ _)) refl

          circle : (y : L) (g : S → L) → (λ _ → y) ≡ g → (u : (s : S) → F (g s)) →
            (s : S) → Path R (g s , u s) (g (ptSn d) , u (ptSn d))
          circle y g = J (λ h _ → (u : (s : S) → F (h s)) →
            (s : S) → Path R (h s , u s) (h (ptSn d) , u (ptSn d)))
            (λ u s → cong (y ,_) (fibre y u s))

      module Reflect (t : Long) where
        open Long t using (read; a₁₃; a₁₄; connected)
        X₁₄ = P.cofib a₁₃
        to-R : X₁₄ → R
        to-R x = read (P.inr x)
        project : X₁₄ → L
        project = fst ∘ to-R
        covers₁₅ : isConnectedFun 15 to-R
        covers₁₅ = isConnectedComp read P.inr 15
          (isConnectedFunSubtr 15 1 read connected)
          (inrConnected 15 (λ _ → tt) a₁₄ (isConnected→isConnectedFun 15 (sphereConnected 14)))
        abstract
          covers : isConnectedFun (6 + n) to-R
          covers = isConnectedFun≤ (6 + n) 15 to-R
            (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc bound))))))
            covers₁₅

          at-point : (g : S → X₁₄) (y : L) → ((s : S) → project (g s) ≡ y) →
            T.∥ ((s : S) → g s ≡ g (ptSn d)) ∥₁
          at-point g y p = T.map (λ lift → λ s → fst (lift s))
            (Dim.sphere d (λ s → fiber (cong to-R) (h s)) λ s → isConnectedCong (5 + n) to-R covers (h s))
            where
            h : (s : S) → to-R (g s) ≡ to-R (g (ptSn d))
            h = circle y (project ∘ g) (sym (funExt p)) (snd ∘ to-R ∘ g)

          reflect : (g : S → X₁₄) → Null (project ∘ g) → Null g
          reflect g = T.rec T.squash₁ λ { (y , p) → T.map
            (λ h → g (ptSn d) , funExt h) (at-point g y (funExt⁻ p)) }

-- Realize a degree-three Moore pair inside the long circle model.
-- Every test of that pair in the five-fold loop fibre descends to
-- a test on the fourteen-skeleton, up to translation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.GroupoidLaws using (lCancel; rCancel; rUnit; lUnit; assoc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.CircleExponents using (at-five)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SevenIncidence using (Long; stages)
open import TripleSphereFibre using (X; Y)
open import TripleSpherePeriods using (Y₄; Y₅)
open import TripleSphereExact using (shift)
open import TripleConeTest using (d; C; q)
open import CellObstruction using (Null; Extend; free; attach; trivial)
import FiveBottom

private
  module Normalize {A B : Pointed₀} (h : typ A → typ (Ω B)) where
    z = h (pt A)
    f : A →∙ Ω B
    f = (λ x → sym z ∙ h x) , lCancel z
    restore : (x : typ A) → z ∙ fst f x ≡ h x
    restore x = assoc z (sym z) _ ∙ cong (_∙ h x) (rCancel z) ∙ sym (lUnit _)

  module Difference (u w : typ C → typ Y) (p : (x : S₊ 5) → u (P.inr x) ≡ w (P.inr x)) where
    f : typ C → typ Y
    f x = u x ∙ sym (w x)
    at : (x : S₊ 5) → f (P.inr x) ≡ refl
    at x = cong (_∙ sym (w (P.inr x))) (p x) ∙ rCancel (w (P.inr x))
    out : S₊ 6 → typ Y
    out north = f (P.inl tt)
    out south = refl
    out (merid x i) = (cong f (P.push x) ∙ at (fst d x)) i
    edge : (x : typ C) → f x ≡ out (fst q x)
    edge (P.inl _) = refl
    edge (P.inr x) = at x
    edge (P.push x i) j = compPath-filler (cong f (P.push x)) (at (fst d x)) j i

    abstract
      same : T.∥ u ≡ w ∥₁
      same = T.map (λ { (v , e) → funExt (λ x →
        rUnit (u x) ∙ cong (u x ∙_) (sym (lCancel (w x))) ∙ assoc (u x) (sym (w x)) (w x)
          ∙ cong (_∙ w x) (edge x ∙ funExt⁻ e (fst q x) ∙ sym (funExt⁻ e south)) ∙ sym (lUnit (w x))) })
        (trivial {X} 5 Y₅ out)

  V = π'Gr 4 Y
  G = π'Gr 4 (Ω (S₊∙ 3))

  abstract
    descends : (h : S₊ 5 → L) → Null (h ∘ fst (degree 4 8) ∘ fst d)
    descends h = T.map (λ { (a , p) → z ∙ a , funExt λ x →
      sym (restore (fst (degree 4 8) (fst d x))) ∙ cong (z ∙_) (funExt⁻ p x) })
      (free ((f ∘∙ degree 4 8) ∘∙ d) (source-degree 4 3 (f ∘∙ degree 4 8)
        ∙ cong (pos 3 ℤ[ G ]·_) (source-degree 4 8 f)
        ∙ sym (multiply G ∣ f ∣₂ 3 8) ∙ multiply G ∣ f ∣₂ 2 12
        ∙ cong (pos 2 ℤ[ G ]·_) (at-five _)
        ∙ rUnitℤ· G (pos 2)))
      where
      open Normalize {S₊∙ 5} {S₊∙ 3} h

    sixteen : (x : fst V) → pos 8 ℤ[ V ]· (pos 2 ℤ[ V ]· x) ≡ x
    sixteen x = sym (multiply V x 8 2) ∙ cong (x M.·_)
      (multiply V x 5 3 ∙ cong (pos 5 ℤ[ V ]·_) (Y₄ x) ∙ rUnitℤ· V (pos 5)) ∙ M.·IdR _
      where module M = GroupStr (snd V)

module On (c : Long) where
  module B = FiveBottom.On (Long.e c)
  open CircleLongTest.On c using (X₁₄; include; extend)
  module D = CircleLongTest.Through.Reflect 1 (8 , refl) c
  module H = CircleLongTest.Through.Reflect 9 ≤-refl c
  module With (b : S₊∙ 5 →∙ B.Y) (deg : ∣ B.project ∘∙ b ∣₂ ≡
          pos 2 ℤ[ π'Gr 4 (S₊∙ 5) ]· ∣ idfun∙ (S₊∙ 5) ∣₂) where
    h = include ∘ fst b ∘ fst (degree 4 8)

    abstract
      extend-bottom : Extend (fst d) h
      extend-bottom = attach (fst d) h (D.reflect (h ∘ fst d)
        (descends (D.project ∘ include ∘ fst b)))

      correct : (v : S₊∙ 5 →∙ Y) → T.∥ fst v ∘ fst B.project ∘ fst b ∘ fst (degree 4 8) ≡ fst v ∥₁
      correct v = T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso
        (source-degree 4 8 (v ∘∙ (B.project ∘∙ b))
          ∙ cong (pos 8 ℤ[ V ]·_) (cong (fst (π'∘∙Hom 4 v)) deg
            ∙ homPresℤ· (π'∘∙Hom 4 v) ∣ idfun∙ (S₊∙ 5) ∣₂ (pos 2)
            ∙ cong (pos 2 ℤ[ V ]·_) (cong ∣_∣₂ (∘∙-idˡ v)))
          ∙ sixteen ∣ v ∣₂))

    module At (m : typ C → X₁₄) (r : (x : S₊ 5) → m (P.inr x) ≡ h x) (w : typ C → typ Y) where
      private module N = Normalize {S₊∙ 5} {X} (w ∘ P.inr)
      abstract
        factors : T.∥ Σ[ k ∈ (X₁₄ → typ Y) ] k ∘ m ≡ w ∥₁
        factors = T.rec2 T.squash₁ (λ { (k , s) p →
          T.map (λ q → (λ y → N.z ∙ k y) , q) (Difference.same (λ x → N.z ∙ k (m x)) w λ x →
            cong (N.z ∙_) (cong k (r x) ∙ s _ ∙ funExt⁻ p x) ∙ N.restore x) })
          (extend N.f) (correct N.f)

        test : (g : S₊∙ 13 →∙ C) → Null (H.project ∘ m ∘ fst g) → Null (w ∘ fst g)
        test g z = T.map2 (λ { (k , p) (x , q) → k x ,
          funExt (λ y → sym (funExt⁻ p (fst g y)) ∙ cong k (funExt⁻ q y)) })
          factors (H.reflect (m ∘ fst g) z)

Result : (typ C → typ Y) → Type₀
Result w = T.∥ Σ[ h ∈ (typ C → L) ] ((g : S₊∙ 13 →∙ C) → Null (h ∘ fst g) → Null (w ∘ fst g)) ∥₁

abstract
  factor : (w : typ C → typ Y) → Result w
  factor w = T.rec T.squash₁ (λ c → T.rec T.squash₁ (λ { (b , d) →
    T.map (λ { (m , p) → On.H.project c ∘ m , On.With.At.test c b d m p w })
      (On.With.extend-bottom c b d) }) (On.B.based c)) stages
