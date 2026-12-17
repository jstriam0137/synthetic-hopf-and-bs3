{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ShortCircleProduct where

-- The two-cell product test for every suspended map Sᵈ → S⁵
-- with 4 ≤ d ≤ 12. The thirteen-skeleton already suffices.
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙; toSuspPointed; suspFun)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (two)
open import StemSeven.ProjectiveExtension using (L)
open import CellObstruction using (Period; Null; free)
open import SevenIncidence using (Long; stages)
open import TripleSphereFibre using (X; Y; module F)
open import FiveBoundary using (v)
open import SuspendedClasses using (up∙; module Right; normalize; pointed)
import CircleCellTest
import FiveBottom
import SevenReflection

open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus'; isOfHLevelPath')
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.MooreJamesCell using (R; b)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import BoundaryTest using (module Adj; module Fibre)
import CellObstruction
open TripleSphereFibre renaming (three to degree-three) using ()

module Through (n : ℕ) (bound : n ≤ 8) where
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
      open SevenReflection.On t public using (X₁₃; to-R; project)
      abstract
        covers : isConnectedFun (6 + n) to-R
        covers = isConnectedFun≤ (6 + n) 14 to-R
          (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc bound))))))
          (SevenReflection.On.covers t)

        at-point : (g : S → X₁₃) (y : L) → ((s : S) → project (g s) ≡ y) →
          T.∥ ((s : S) → g s ≡ g (ptSn d)) ∥₁
        at-point g y p = T.map (λ lift → λ s → fst (lift s))
          (Dim.sphere d (λ s → fiber (cong to-R) (h s)) λ s → isConnectedCong (5 + n) to-R covers (h s))
          where
          h : (s : S) → to-R (g s) ≡ to-R (g (ptSn d))
          h = circle y (project ∘ g) (sym (funExt p)) (snd ∘ to-R ∘ g)

        reflect : (g : S → X₁₃) → Null (project ∘ g) → Null g
        reflect g = T.rec T.squash₁ λ { (y , p) → T.map
          (λ h → g (ptSn d) , funExt h) (at-point g y (funExt⁻ p)) }

    module K = Fibre degree-three (toSuspPointed (S₊∙ 10))
    module V₉ = Adj {S₊∙ 9} K.test
    module V₈ = Adj {S₊∙ 8} V₉.lower
    module V₇ = Adj {S₊∙ 7} V₈.lower
    module V₆ = Adj {S₊∙ 6} V₇.lower
    module V₅ = Adj {S₊∙ 5} V₆.lower

    abstract
      obstruction : (g : S₊∙ d →∙ S₊∙ 5) → Null (fst v ∘ fst g) →
        isInIm (F.A→B (9 + n)) ∣ up∙ 6 g ∣₂
      obstruction g z = T.map (λ { (u , e) → ∣ u ∣₂ ,
          pointed (isConnectedSubtr 3 9 (sphereConnected 11))
            (degree-three ∘∙ u) (suspMap (8 + n) (up∙ 5 g))
              (e ∙ funExt λ { north → refl ; south → refl ; (merid a i) → refl })
          ∙ cong ∣_∣₂ (sym (normalize (8 + n) (up∙ 5 g))) })
        (K.At.factor (up∙ 5 g)
          (V₉.raise (fst (up∙ 4 g)) (V₈.raise (fst (up∙ 3 g))
            (V₇.raise (fst (up∙ 2 g)) (V₆.raise (suspFun (fst g)) (V₅.raise (fst g) z))))))

    module Twice (a : S₊∙ (3 + n) →∙ S₊∙ 4) (p : Period 3 4 Y) where
      g = suspFun∙ (fst a)
      pre = Right.pre a Y
      G = π'Gr 4 Y
      H = π'Gr (3 + n) Y
      U = π'Gr 4 (S₊∙ 5)
      w : fst H
      w = ∣ v ∘∙ g ∣₂
      abstract
        three : pos 3 ℤ[ H ]· w ≡ 1π' d
        three = sym (homPresℤ· pre ∣ v ∣₂ (pos 3))
          ∙ cong (fst pre) (p _) ∙ IsGroupHom.pres1 (snd pre)

        reflect : (d : S₊∙ 5 →∙ S₊∙ 5) →
          ∣ d ∣₂ ≡ pos 2 ℤ[ U ]· ∣ id∙ (S₊∙ 5) ∣₂ →
          Null (fst v ∘ fst d ∘ fst g) → Null (fst v ∘ fst g)
        reflect d e z = free (v ∘∙ g) (sym (snd (two 1) H w three)
          ∙ cong (pos 2 ℤ[ H ]·_) (sym (homPresℤ· pre ∣ v ∣₂ (pos 2))
            ∙ cong (fst pre) (sym (cong (pos 2 ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idˡ v)))
              ∙ sym (homPresℤ· (π'∘∙Hom 4 v) ∣ id∙ _ ∣₂ (pos 2))
              ∙ cong (fst (π'∘∙Hom 4 v)) (sym e)) ∙ CellObstruction.pointed ((v ∘∙ d) ∘∙ g) z)
          ∙ rUnitℤ· H (pos 2))

    module Product (h : S₊ 5 → L) (g : S₊∙ d →∙ S₊∙ 5) where
      adj : S₊∙ 6 →∙ S₊∙ 3
      fst adj north = north
      fst adj south = north
      fst adj (merid u i) = h u i
      snd adj = refl

      abstract
        reflects : ∣ adj ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' (5 + n) → Null (h ∘ fst g)
        reflects z = T.map (λ { (v , e) → h (fst g (ptSn d)) , funExt λ x →
          subst (λ u → cong u (merid x) ≡ cong u (merid (ptSn d))) (sym e) refl })
          (free (adj ∘∙ suspFun∙ (fst g)) z)

  module With (p₄ : Period 3 4 Y) (p₅ : Period 1 5 Y) (p₆ : Period 1 6 Y)
      (q₈ : Period 9 8 X) (p₈ : Period 9 8 Y)
      (p₉ : Period 1 9 Y) (p₁₀ : Period 1 10 Y) (q₁₂ : Period 9 12 X)
      (a : S₊∙ (3 + n) →∙ S₊∙ 4) where
    private
      g = suspFun∙ (fst a)
      module At (c : Long) where
        module B = FiveBottom.On (Long.e c)
        module R = Reflect c
        open CircleCellTest.On c
        module W = CircleCellTest.On.With c X p₄ p₅ p₆ q₈ p₈ p₉ p₁₀ q₁₂

        module Bottom (b : S₊∙ 5 →∙ B.Y) (deg : ∣ B.project ∘∙ b ∣₂ ≡
            pos 2 ℤ[ π'Gr 4 (S₊∙ 5) ]· ∣ id∙ (S₊∙ 5) ∣₂) where
          u = include ∘ fst b
          module P = Product (R.project ∘ u) g
          abstract
            factor : ∣ P.adj ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' (5 + n) → isInIm (F.A→B (9 + n)) ∣ up∙ 6 g ∣₂
            factor e = obstruction g (Twice.reflect a p₄ (B.project ∘∙ b) deg
              (T.map2 (λ { (k , s) (y , eq) → k y , funExt λ z →
                sym (s (fst b (fst g z))) ∙ cong k (funExt⁻ eq z) })
                (W.extend v) (R.reflect (u ∘ fst g) (P.reflects e))))

    abstract
      detects : ¬ isInIm (F.A→B (9 + n)) ∣ up∙ 6 g ∣₂ →
        T.∥ Σ[ h ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ¬ (∣ h ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' (5 + n)) ∥₁
      detects nz = T.rec T.squash₁ (λ c → T.map
        (λ { (b , d) → At.Bottom.P.adj c b d , λ e → nz (At.Bottom.factor c b d e) })
        (FiveBottom.On.based (Long.e c))) stages
