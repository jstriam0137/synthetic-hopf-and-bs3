{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdPlaneJames where

-- The two relevant James columns, with the same normalized map at both
-- levels. Quaternionic splitting gives the injectivity used by reflection.

private module JamesTwelfthColumn where
  -- In degree 24 the pure James column is an equivalence with any
  -- coefficients killed by two. This gives binary EHP one degree higher.

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.HITs.Sn using (S₊∙)
  open import StemSeven.ProjectiveExtension using (L)
  open import StemSeven.MiddleCoordinates using (D₂)

  private module TwelfthWordReduction where
    -- Compute h*γ₆ integrally. The two occurrences of the sign in h*γ₁
    -- cancel. Keep the odd factors 105, 9 and 11 separate throughout.

    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
    open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; ·-comm; isSetℕ; module PlusBis)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Homotopy.Connected using (isConnectedRetract; isConnectedSubtr)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.ZCohomology.Base using (coHom; coHomK)
    open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; _+ₕ_; -ₕ_)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
    open import Cubical.ZCohomology.RingStructure.RingLaws using (assoc-⌣; -ₕDistₗ; -ₕDistᵣ)
    open import StemSeven.WordCoordinates using (encode; D₁; connected)
    open import StemSeven.JamesPowers using (mul; right; left; square; Power; W)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import EvenWordSquare using (module Four)
    import StemSeven.RimRunClasses as James
    import FiveClasses as F
    import FourthWordPower as R
    import FifthWordPower as Q
    import StemSeven.JamesProduct as P
    import StemSeven.JamesInduction as Ind
    import JamesCoefficients as C
    import JamesWordCancellation as Cancel
    open ST using (∣_∣₂)

    sixth = R.next 20 Q.quintic
    coordinate = sixth ∘ fst F.encode

    private
      K = coHomGr 24 L
      conn = isConnectedRetract 2 (invEq encode) (fst encode) (secEq encode) (isConnectedSubtr 2 1 connected)
      cancel : (m : ℕ) (u v : coHom 24 L) → mul (suc m) u ≡ mul (suc m) v → u ≡ v
      cancel m = Cancel.On.At.Along.cancel 0 m conn encode 12

      abstract
        linear-agrees : ∣ Four.linear ∣₂ ≡ ∣ P.linear ∣₂
        linear-agrees = Ind.On.induction (S₊∙ 4) 4 Four.linear P.linear refl λ a w ih →
          cong (∣ Four.u ∘ a ∣₂ +ₕ_) ih

        commute : (m n : ℕ) (u : coHom 24 L) → mul m (mul n u) ≡ mul n (mul m u)
        commute m n u = sym (multiply K u m n) ∙ cong (λ k → mul k u) (·-comm m n) ∙ multiply K u n m

        collect : (u : coHom 24 L) → mul 105 (mul 45 (mul 66 u)) ≡
          mul 30 (mul 105 (mul 9 (mul 11 u)))
        collect u = cong (mul 105) (multiply K (mul 66 u) 5 9
          ∙ cong (mul 5) (cong (mul 9) (multiply K u 6 11) ∙ commute 9 6 (mul 11 u))
          ∙ sym (multiply K (mul 9 (mul 11 u)) 5 6)) ∙ commute 105 30 (mul 9 (mul 11 u))

    module At (d : W → coHomK 20) (e : W → coHomK 22) (f : W → coHomK 24)
      (eleven : Power 20 11 d e) (twelve : Power 22 12 e f) where
      D₁₀ = ∣ d ∘ fst encode ∣₂
      D₁₁ = ∣ e ∘ fst encode ∣₂
      D₁₂ = ∣ f ∘ fst encode ∣₂
      private
        abstract
          reassociate : D₁ ⌣ (D₁ ⌣ D₁₀) ≡ (D₁ ⌣ D₁) ⌣ D₁₀
          reassociate = assoc-⌣ 2 2 20 D₁ D₁ D₁₀
            ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₁₀))
              (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 20)) refl) ∙ transportRefl _

      abstract
        divided : D₂ ⌣ D₁₀ ≡ mul 66 D₁₂
        divided = cancel 1 _ _
          (sym (left 4 20 2 D₂ D₁₀) ∙ cong (_⌣ D₁₀) (sym (square (fst encode)))
          ∙ sym reassociate ∙ cong (D₁ ⌣_) (eleven (fst encode))
          ∙ right 2 22 11 D₁ D₁₁ ∙ cong (mul 11) (twelve (fst encode))
          ∙ sym (multiply K D₁₂ 11 12) ∙ multiply K D₁₂ 2 66)

      module On (h : James.U →∙ James.V) (p : James.Agreement h)
        (D₈ : coHom 16 L) (product : D₂ ⌣ D₈ ≡ mul 45 D₁₀)
        (fourth : ∣ R.quartic ∘ fst F.encode ∘ fst h ∣₂ ≡ mul 105 D₈) where
        private
          module M = C.On h p using (a; four)
          open M using (a)
          w = fst F.encode ∘ fst h
          v = ∣ Q.quintic ∘ w ∣₂
          b = ∣ coordinate ∘ fst h ∣₂

          abstract
            first : ∣ Four.linear ∘ w ∣₂ ≡ a
            first = cong (coHomFun 4 (fst h)) (cong (coHomFun 4 (fst F.encode)) linear-agrees
              ∙ cong ∣_∣₂ (sym F.linear))

            fifth : mul 5 v ≡ mul 105 (a ⌣ D₈)
            fifth = sym (Q.fifth w) ∙ cong₂ _⌣_ first fourth ∙ right 4 16 105 a D₈

            orient : a ⌣ (a ⌣ D₈) ≡ D₂ ⌣ (D₂ ⌣ D₈)
            orient = choose M.four
              where
              choose : (a ≡ D₂) ⊎ (a ≡ -ₕ D₂) → a ⌣ (a ⌣ D₈) ≡ D₂ ⌣ (D₂ ⌣ D₈)
              choose (inl r) = cong (λ x → x ⌣ (x ⌣ D₈)) r
              choose (inr r) = cong (λ x → x ⌣ (x ⌣ D₈)) r
                ∙ cong ((-ₕ D₂) ⌣_) (sym (-ₕDistₗ 4 16 D₂ D₈))
                ∙ sym (-ₕDistₗ 4 20 D₂ (-ₕ (D₂ ⌣ D₈)))
                ∙ cong -ₕ_ (sym (-ₕDistᵣ 4 20 D₂ (D₂ ⌣ D₈)))
                ∙ GroupTheory.invInv K (D₂ ⌣ (D₂ ⌣ D₈))

            times-thirty : mul 30 b ≡ mul 105 (mul 45 (mul 66 D₁₂))
            times-thirty = multiply K b 5 6
              ∙ cong (mul 5) (sym (Q.advance 15 5 R.quartic Q.fifth w) ∙ cong (_⌣ v) first)
              ∙ sym (right 4 20 5 a v) ∙ cong (a ⌣_) fifth ∙ right 4 20 105 a (a ⌣ D₈)
              ∙ cong (mul 105) (orient ∙ cong (D₂ ⌣_) product ∙ right 4 20 45 D₂ D₁₀
                ∙ cong (mul 45) divided)

        abstract
          formula : ∣ coordinate ∘ fst h ∣₂ ≡ mul 105 (mul 9 (mul 11 D₁₂))
          formula = cancel 29 _ _ (times-thirty ∙ collect D₁₂)

        module ModTwo (G : Group₀) (kill : (x : fst G) → GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G))
          (g : GroupHom K G) where
          private
            module U = GroupStr (snd G)
            odd : (k : ℕ) (x : fst G) → pos (suc (k · 2)) ℤ[ G ]· x ≡ x
            odd zero x = U.·IdR x
            odd (suc k) x = cong (x U.·_) (cong (x U.·_) (odd k x) ∙ kill x) ∙ U.·IdR x
            abstract
              mod : (k : ℕ) (x : coHom 24 L) → fst g (mul (suc (k · 2)) x) ≡ fst g x
              mod k x = homPresℤ· g x _ ∙ odd k (fst g x)
          abstract
            reduced : fst g ∣ coordinate ∘ fst h ∣₂ ≡ fst g D₁₂
            reduced = cong (fst g) formula ∙ mod 52 (mul 9 (mul 11 D₁₂)) ∙ mod 4 (mul 11 D₁₂) ∙ mod 5 D₁₂

  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Equiv
  open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
  import Cubical.HITs.James.Base as J
  open import Cubical.HITs.Susp using (toSuspPointed)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK; coHom)
  open import Cubical.ZCohomology.GroupStructure using (_+ₖ_)
  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
  import Cubical.Cohomology.EilenbergMacLane.Base as H
  open import StemSeven.WordCoordinates using (encode)
  open import StemSeven.JamesPowers using (W; S; u; Power; mul)
  open import JamesRestriction using (V)
  open import CohomologyCoordinates
  open import DividedCoordinates using (cup)
  open import WordClasses using (module Step)
  open import FibreCohomology using (fibre)
  open import LoopDetection using (Mod)
  open import EighthDividedPower using (module Next)
  open TwelfthWordReduction using (coordinate; sixth; module At)
  import BouquetCohomology as BC
  import MixedProduct as P
  import MixedExtension as M
  import CoefficientShift as Shift
  import ChangeCoefficients as Change
  import FiveVanish as Vanish
  import OddJames
  import NineJamesBouquet as Bouquet
  import JamesRestriction as Restrict
  import BottomConnectivity as Bottom
  import FiveClasses as F
  import FourthWordPower as R
  import FifthWordPower as Q
  import StemSeven.RimRunClasses as James

  module From (d : W → coHomK 20) (e : W → coHomK 22)
    (law : (x : S) (w : W) → e (x J.∷ w) ≡ (u x ⌣ₖ d w) +ₖ e w)
    (eleven : Power 20 11 d e)
    (upper22 : (A : AbGroup ℓ-zero) → Coordinates 22 e (EM∙ A 22))
    (lower20 : (A : AbGroup ℓ-zero) → Coordinates 20 (Q.quintic ∘ fst F.encode) (EM∙ A 20)) where

    module Twelve = Next 19 11 d e law using (coefficient; word)
    module Calculation = At d e Twelve.word eleven (Twelve.coefficient eleven) using (module On; D₁₀)
    private
      abstract
        upper : (A : AbGroup ℓ-zero) → Coordinates 24 Twelve.word (EM∙ A 24)
        upper A = Step.raise A 1 20 e Twelve.word (Shift.On.shift 2 20 A (cup 2 22))
          (Shift.On.shifts 2 20 A (cup 2 22)) (λ f w x → With.At.add A 23 f _ _) (upper22 A)

        lower : (A : AbGroup ℓ-zero) → Coordinates 24 coordinate (EM∙ A 24)
        lower A = transport-coordinates F.encode 24 sixth (EM∙ A 24)
          (Step.raise A 3 18 Q.quintic sixth (Shift.On.shift 4 18 A (cup 4 20))
            (Shift.On.shifts 4 18 A (cup 4 20)) (λ f w x → With.At.add A 23 f _ _) previous)
          where
          previous : Coordinates 20 Q.quintic (EM∙ A 20)
          previous = subst (λ q → Coordinates 20 q (EM∙ A 20))
            (funExt λ w → cong Q.quintic (secEq F.encode w))
            (transport-coordinates (invEquiv F.encode) 20 (Q.quintic ∘ fst F.encode)
              (EM∙ A 20) (lower20 A))

    module On (h : James.U →∙ James.V) (p : James.Agreement h)
      (D₈ : coHom 16 L) (product : D₂ ⌣ D₈ ≡ mul 45 Calculation.D₁₀)
      (fourth : ST.∣ R.quartic ∘ fst F.encode ∘ fst h ∣₂ ≡ mul 105 D₈) where
      module Read = Calculation.On h p D₈ product fourth using (module ModTwo)

      module Column (A : AbGroup ℓ-zero) (two : (x : fst A) →
        pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
        module B = BC.On (fst h) A using (column; source)
        private
          module C = P.On V A 24 using (include; pure)
          K = AbGroup→Group (H.coHomGr 24 A L)
          source : (coHomK-ptd 24 →∙ EM∙ A 24) ≃ B.source 24
          source = compEquiv (realize 24 coordinate (EM∙ A 24) , lower A)
            (ST.map C.include , C.pure (subst (λ Z → isContr ST.∥ (V → Z) ∥₂)
              (sym (OddJames.On.sphere A 2 22)) (Vanish.On.degree A 5)))

          abstract
            pure : (f : coHomK-ptd 24 →∙ EM∙ A 24) →
              B.column 24 (fst source f) ≡ realize 24 (Twelve.word ∘ fst encode) (EM∙ A 24) f
            pure f = cong ST.∣_∣₂ (M.On.Constant.pure A 24 (fst h) (fst f ∘ coordinate))
              ∙ Read.ModTwo.reduced K (Change.On.ModTwo.double A 23 two L)
                (Change.On.Map.induced A 23 f L)

        abstract
          equivalence : isEquiv (B.column 24)
          equivalence = rCancelIsEquiv (B.column 24) (fst source)
            (subst isEquiv (sym (funExt pure)) (transport-coordinates encode 24 Twelve.word (EM∙ A 24)
              (upper A))) (snd source)

      module Along (j : S₊∙ 2 →∙ π'LES.fib h)
        (triangle : (x : S) → fst (fst j x) ≡ fst (toSuspPointed (S₊∙ 2)) x)
        (below : (A : AbGroup ℓ-zero) (two : (x : fst A) →
          pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) → BC.On.Below (fst h) A 23) where
        abstract
          acyclic : Mod 2 (π'LES.fib j) 22
          acyclic A two = fibre (fst j) (Bottom.Fibre.connected h) A 22
            (isEquiv→isEmbedding (Restrict.restriction (fst h) refl (fst j) triangle A 23
              (Bouquet.On.embedding (fst h) A 24 (below A two , Column.equivalence A two))))
            (pt (π'LES.fib h))

private module ThirdJamesParity where
  -- The first James invariant on S³ takes values of order dividing two.
  -- The reflected adjoint is the negative, since E₃ is injective. Reading
  -- its ordered pairs, on the other hand, does not change the result.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)

  private module ThirdJamesReflection where
    -- The ordered James readout on ΩS³ is unchanged by the degree −1
    -- letter reflection, independently of any choice of James axes.

    open import Cubical.HITs.Sn using (S₊∙)
    open import ReflectingJamesReadout using (james; ordered)
    open import JamesPairSymmetry using (reflection; module On)

    private
      p = fst ordered
      r = fst (snd ordered)
      l = fst (snd (snd ordered))
      agree = snd (snd (snd ordered))

    abstract
      invariant : T.∥ ((a : typ (Ω (S₊∙ 3))) → fst james a ≡ fst james (cong reflection a)) ∥₁
      invariant = T.map (λ h a → agree a ∙ h a ∙ sym (agree (cong reflection a))) (On.invariant p r l)

  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊; S₊∙; σ-invSphere)
  open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isMono; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import SyntheticGeometry.BS3.SuspensionInversion using (module Stable)
  open import SevenFibreHopf using (module Adj)
  open import JamesPairSymmetry using (reflection)
  open import ReflectingJamesReadout using (james)
  open ThirdJamesReflection using (invariant)
  import LoopInverseAction
  open IsGroupHom

  module At (n : ℕ) where
    private
      m = suc n
      X = S₊∙ 3
      L = Ω X
      module A = Adj (S₊∙ 2) n
      module B = Adj X m
      module C = Adj (S₊∙ 4) n using (up)
      module Negative = LoopInverseAction.At (S₊∙ 4) m using (action; reverse)
      D = π'Gr n L
      σ = toSuspPointed X
      letter = π'∘∙Hom m σ
      post = π'∘∙Hom {A = L} {B = L} n (cong reflection , refl)
      module V = GroupStr (snd D)
      read = π'∘∙Hom n james
      module Y = GroupStr (snd (π'Gr m (S₊∙ 5)))

    E = suspMapπ'Hom {A = X} m
    H = compGroupHom A.down (compGroupHom read C.up)

    private
      reflected : (x : fst D) → fst letter (fst A.up (fst post x)) ≡
        fst Negative.reverse (fst letter (fst A.up x))
      reflected = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ t → cong (fst σ) (step f t
          ∙ Stable.stable-flip (S₊ 1) (fst (botᵣ {A = S₊∙ 2} m f) t))
          ∙ σ-invSphere 2 (fst (botᵣ {A = S₊∙ 2} m f) t)))
        where
        step : (f : S₊∙ m →∙ L) (t : S₊ (suc m)) →
          fst (botᵣ {A = S₊∙ 2} m ((cong reflection , refl) ∘∙ f)) t
            ≡ reflection (fst (botᵣ {A = S₊∙ 2} m f) t)
        step f north = refl
        step f south = refl
        step f (merid a i) = refl

      abstract
        square : (x : fst (π'Gr m X)) → fst E x ≡ fst B.up (fst letter x)
        square = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂ (bot□ {A = X} m f)

        negative : isMono E → (x : fst D) → fst post x ≡ V.inv x
        negative mono x = sym (Iso.ret (fst A.adj) _)
          ∙ cong (fst A.down) (mono {fst A.up (fst post x)} {fst A.up (V.inv x)}
            (square (fst A.up (fst post x))
            ∙ cong (fst B.up) (reflected x ∙ Negative.action (fst letter (fst A.up x))
              ∙ sym (presinv (snd letter) (fst A.up x))
              ∙ cong (fst letter) (sym (presinv (snd A.up) x)))
            ∙ sym (square (fst A.up (V.inv x))))) ∙ Iso.ret (fst A.adj) _

        unchanged : (x : fst D) → fst read x ≡ fst read (fst post x)
        unchanged = S.elim (λ _ → S.isSetPathImplicit) λ f →
          T.rec (S.squash₂ _ _) (λ t → cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt λ u → t (fst f u)))) invariant

    abstract
      twice : isMono E → (x : fst (π'Gr m X)) → fst H x Y.· fst H x ≡ Y.1g
      twice mono x = cong (fst H x Y.·_) (cong (fst C.up)
        (unchanged u ∙ cong (fst read) (negative mono u) ∙ presinv (snd read) u)
        ∙ presinv (snd C.up) (fst read u)) ∙ Y.·InvR _
        where
        u : fst D
        u = fst A.down x

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import JamesTest using (Agreement)
open import LoopDetection using (Mod)
open import ThirteenLow using (module Hopf)
open import ThreeByThree using (Period)
open import ReflectingJamesReadout using (james; comparison)
open import TenthWordProduct using (decic; divided)
open import TwelfthJamesColumn using (module Coefficient)
open import MooreJamesThird using (module Suspension)
open import JamesEleventhColumn using (undecic; eleventh-product; upper)
import JamesConnectivity
import JamesTenthColumn
import JamesEleventhColumn

import ThirdPlaneApplication

private
  module Words = JamesTwelfthColumn.From decic undecic (λ _ _ → refl)
    eleventh-product upper JamesTenthColumn.Words.lower

  module At (p : Agreement james) where
    module A = JamesEleventhColumn.On james p using (module Column; module D; acyclic)
    module R = Words.On james p Coefficient.D₈ divided (Coefficient.On.formula james p)
      using (module Along)
    j = A.D.X.j

    abstract
      high : Mod 2 (π'LES.fib j) 22
      high = R.Along.acyclic j (λ _ → refl) A.Column.below

      low : Mod 2 (π'LES.fib j) 21
      low = A.acyclic

module Plane = ThirdPlaneApplication.At james (Agreement james) comparison At.j
  (λ _ _ → refl) (JamesConnectivity.On.connected-four james) At.low At.high
  (Hopf.chart 18) (Hopf.chart 19)

module Twice (n : ℕ) where
  private
    module A = ThirdJamesParity.At n using (E; H; twice)
    module V = GroupStr (snd (π'Gr (suc n) (S₊∙ 5)))
  abstract
    period : (x : fst (π'Gr (suc n) (S₊∙ 3))) →
      Period 2 (π'Gr (suc n) (S₊∙ 5)) (fst A.H x)
    period x = cong (fst A.H x V.·_) (V.·IdR _)
      ∙ A.twice (isInjective→isMono A.E (Suspension.injective (suc n))) x
