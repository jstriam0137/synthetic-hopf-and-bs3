{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSixComplete where

-- The two columns of the low matrix have a common value. The
-- resulting primitive bracket on S⁹ prevents the binary extension
-- from splitting and gives the order-eight test one sphere higher.

import Cubical.HITs.PropositionalTruncation as T

private module FifthMatrixZero where
  -- Adjunction yields the desired relation between the two symbols
  -- without ever nulling either right composite on the five-sphere.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import SevenFibreHopf using (module Adj)
  open import LowProducts using (ν; η)
  open import FiveFibre using (James; Agreement)

  private module FifthFibreMatrix where
    -- The two comparison lifts are unique in degrees five and eleven.
    -- Thus they coincide with the lifts obtained by choosing arbitrary
    -- nullhomotopies of the doubled entries.
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.HITs.SetTruncation as S using (∣_∣₂; ∥_∥₂)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import FifthDoubleLoop using (X; j; D; d; action; double; A; module L)
    open import FifthEtaReflection using (Y)
    open import StableStems.Vanishing using (fourth-stem)
    open import HigherStems.ScalarComposition using (target-degree)
    open import HigherStems.EtaPrimary using (two-η)
    open import HopfStable.Connectivity using (connected-pi'-contractible)
    import FifthFibrePair as P
    import FifthInvolution as V
    import MatrixFibre as Matrix
    open IsGroupHom

    f = j ∘∙ η 1

    private
      repr : {Z : Type₀} (x : ∥ Z ∥₂) → T.∥ Σ[ z ∈ Z ] ∣ z ∣₂ ≡ x ∥₁
      repr = S.elim (λ _ → isProp→isSet T.squash₁) λ z → T.∣ z , refl ∣₁

      abstract
        first : ∣ D ∘∙ f ∣₂ ≡ 1π' 5
        first = cong ∣_∣₂ (sym (∘∙-assoc D j (η 1)) ∙ cong (_∘∙ η 1) action ∙ ∘∙-assoc j d (η 1))
          ∙ cong (fst (π'∘∙Hom 4 j)) (target-degree (η 0) 2 ∙ two-η 1)
          ∙ pres1 (snd (π'∘∙Hom 4 j))

        last : (x : fst A) → fst (L.up 10) x ≡ V.u → fst (π'∘∙Hom 10 D) x ≡ 1π' 11
        last x e = double x ∙ isoFunInjective (fst (L.adj 10)) (pos 2 ℤ[ A ]· x) (1π' 11)
          (homPresℤ· (L.up 10) x (pos 2) ∙ cong (pos 2 ℤ[ V.A ]·_) e ∙ V.order ∙ sym (pres1 (snd (L.up 10))))

        low : isContr (π' 6 Y)
        low = connected-pi'-contractible {A = Y} 5
          (isConnectedSubtr 8 1 (isConnectedPath 9 (sphereConnected 9) _ _))

        high : isContr (π' 12 Y)
        high = isOfHLevelRetractFromIso 0 (fst (Adj.adj (S₊∙ 8) 11)) (fourth-stem 3)

    module With (h : James) (p : Agreement h) where
      module Q = P.With h p using (module F; module O; U; left; left-map; pairs; pre; read)
      module T₀ = Matrix.Along D h using (module At)
      open Q using (module F; left-map; left; pre; read; U)
      open Q.O using (project)

      Result = Σ[ g ∈ (S₊∙ 11 →∙ X) ] Σ[ β ∈ (S₊∙ 14 →∙ S₊∙ 5) ]
        (fst (L.up 10) ∣ g ∣₂ ≡ V.u) × (∣ β ∣₂ ≡ P.b) × T₀.At.Goal f g β (ν 6)

      private
        abstract
          mono : (n : ℕ) → isContr (π' (suc (suc n)) Y) → isInjective (F.fib→A n)
          mono n c x e = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
            ∙ cong (fst (F.B→fib n)) (isContr→isProp c v (1π' (suc (suc n))))
            ∙ pres1 (snd (F.B→fib n)) }) (F.Ker-fib→A⊂Im-B→fib n x e)

        module On (u : S₊∙ 11 →∙ F.fib) (β : S₊∙ 14 →∙ S₊∙ 5)
          (r : fst read ∣ u ∣₂ ≡ V.u) (s : ∣ β ∣₂ ≡ P.b) (t : fst left P.b ≡ fst pre ∣ u ∣₂) where
          g = project ∘∙ u
          module B = T₀.At f g β (ν 6)
          module At (l : B.M.Left) (m : B.M.Right) where
            module C = B.Filled l m using (module P; module Q)

            abstract
              first-lift : ∣ C.P.upper ∣₂ ≡ ∣ left-map ∣₂
              first-lift = isInjective→isMono (F.fib→A 4) (mono 4 low) {∣ C.P.upper ∣₂} {∣ left-map ∣₂}
                (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

              next-lift : ∣ C.Q.upper ∣₂ ≡ ∣ u ∣₂
              next-lift = isInjective→isMono (F.fib→A 10) (mono 10 high) {∣ C.Q.upper ∣₂} {∣ u ∣₂}
                (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

              equal : ∣ C.P.upper ∘∙ β ∣₂ ≡ ∣ C.Q.upper ∘∙ ν 6 ∣₂
              equal = cong (S.map (_∘∙ β)) first-lift ∙ cong (fst left) s ∙ t
                ∙ cong (fst pre) (sym next-lift)

          abstract
            value : T.∥ Result ∥₁
            value = T.rec2 T.squash₁ (λ l m → T.map (λ z → g , β , r , s , z)
              (B.Filled.value l m (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
                (At.equal l m))) (Iso.fun S.PathIdTrunc₀Iso first)
              (Iso.fun S.PathIdTrunc₀Iso (last ∣ g ∣₂ r))

      abstract
        result : T.∥ Result ∥₁
        result = T.rec T.squash₁ (λ { (x , e , a) → T.rec2 T.squash₁
          (λ { (u , k) (β , s) → On.value u β (cong (fst read) k ∙ e) s (a ∙ cong (fst pre) (sym k)) })
          (repr x) (repr P.b) }) Q.pairs

  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import BinaryJamesFour using (H; source)
  open import FifthDoubleLoop using (X; e; D; module L)
  open FifthFibreMatrix using (f)
  open import FifthSigmaNuMark using (b)
  open import HigherStems.ScalarComposition using (degree)
  open import HigherStems.SuspendedDegree using (ordinary-degree-class)
  import FifthFibrePair as P

  import FifthInvolution as V
  import StemSeven.EtaPre as Pre
  import MatrixAdjunction
  import TodaMatrix
  open IsGroupHom

  module Symbol (v : V.Rep) = TodaMatrix.Pair (degree 4 2) (η 2) (fst v) b (ν 7)

  Goal : James → Type₀
  Goal h = Σ[ v ∈ V.Rep ] Σ[ z ∈ fst source ] Symbol.Member v z × isInKer (H h) z

  private
    module A = MatrixAdjunction.Over (S₊∙ 4)
    module B = GroupStr (snd source)
    module R = Adj (S₊∙ 8) 14 using (up)
    result = π'Gr 15 (S₊∙ 9)

    abstract
      square : A.ε ∘∙ suspFun∙ (fst D) ≡ e ∘∙ A.ε
      square = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid q i) → refl }) , refl)

  module With (h : James) (p : Agreement h) where
    private
      module M = FifthFibreMatrix.With h p

      abstract
        vanishing : (x : π' 15 X) → isInKer (π'∘∙Hom 14 h) x →
          isInKer (H h) (B.inv (fst (L.up 14) x))
        vanishing x zero = presinv (snd (H h)) (fst (L.up 14) x)
          ∙ cong (GroupStr.inv (snd result)) (cong (fst (R.up)) (cong (fst (π'∘∙Hom 14 h))
              (Iso.ret (fst (L.adj 14)) x) ∙ zero) ∙ pres1 (snd R.up))
          ∙ GroupTheory.inv1g result

      module At (g : S₊∙ 11 →∙ X) (β : S₊∙ 14 →∙ S₊∙ 5)
        (r : fst (L.up 10) ∣ g ∣₂ ≡ V.u) (t : ∣ β ∣₂ ≡ P.b) where
        v : V.Rep
        v = botᵣ {A = S₊∙ 4} 11 g , r
        module J = A.For (fst e) refl D square f g β (ν 6) using (send)

        abstract
          value : M.T₀.At.Goal f g β (ν 6) → Goal h
          value (x , m , y) = v , B.inv (fst (L.up 14) x) ,
            J.send (degree 4 2) (η 2) (fst v) b (ν 7) (ordinary-degree-class 3 2) P.first-entry refl
               (cong ∣_∣₂ (Pre.With.to-normal β)
                 ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 5} 13)) t ∙ P.right-entry)
               (cong ∣_∣₂ (Pre.With.to-normal (ν 6))) x m ,
            vanishing x y

    abstract
      exists : T.∥ Goal h ∥₁
      exists = T.map (λ { (g , β , r , t , u) → At.value g β r t u }) M.result

private module FourteenSixIntegral where
  -- The σ″σ₁₃ order test controls only the binary extension.
  -- The ternary axis comes by suspension in either case.
  open import Cubical.Foundations.Prelude hiding (Cube)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
  open import StemSeven.TorsionTransfer using (inverse)
  import StemSeven.CoprimeSplit as CRT
  open import ChosenCharts using (C; _⊕_)
  open import SplitKernel using (Cube)
  open import PlaneExtension using (Line)
  open import ThreeByThree using (Period)
  open import FourteenFifthBounds using (six)
  open import FourteenFifthComplete using (twenty-six-three)
  open import FourteenOddDouble using (A₆)
  open import FourteenSixExtension using (a₀; Live; cyclic; split)

  private
    module S = CRT.On A₆ (π'-comm 18 {A = S₊∙ 6}) using (module Split; full)
    assemble = compGroupEquiv
      (S.Split.equivalence 4 3 (inverse 4 3 3 2 refl)) (S.full 12 six)

  abstract
    cyclic-chart : Live → T.∥ GroupEquiv (Line ⊕ C 3) A₆ ∥₁
    cyclic-chart t = T.rec2 T.squash₁ (λ a b → T.∣ compGroupEquiv (CRT.product a b) assemble ∣₁)
      (cyclic t) twenty-six-three

    split-chart : Period 6 A₆ a₀ → T.∥ GroupEquiv (Cube ⊕ C 3) A₆ ∥₁
    split-chart t = T.rec2 T.squash₁ (λ a b → T.∣ compGroupEquiv (CRT.product a b) assemble ∣₁)
      (split t) twenty-six-three

private module SixthZetaCriterion where
  -- If the lift over ση² had period two at the prime 2, the entire
  -- four-torsion group would be elementary abelian. A primitive value
  -- of ⟨2,η,h⟩ is incompatible with this split extension.
  open import Cubical.Foundations.Prelude hiding (Cube; lift)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import FourteenOddDouble using (A₆; E₅; E₆)

  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import FourteenFifthBounds using (six)
  open import FourteenSixBinaryBound using (module Four; include)
  open import FourteenSixExtension using (Binary; a₀; Live; split)
  open import FourteenFifthComplete using (image-four)
  open import FourteenOddDouble using (E₄)
  open import SplitKernel using (C₂; Cube)
  open import StemSeven.FourthStem using (q)
  open import StemSeven.Cyclic120 using (module Chart)
  open import SuspensionComposition using (module Post)
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import SixthZetaDetector using (post; Y; detects)
  import SixthZetaHalves as Z
  import ZetaDescent as D
  import SixthBinaryInjection as Injection
  import Cubical.HITs.SetTruncation as ST

  private
    module A = GroupStr (snd A₆) using (is-set)
    module B = GroupStr (snd Binary)
    bit = Chart.period 1 C₂ idGroupEquiv

    abstract
      exponent : Period 6 A₆ a₀ → (x : fst Binary) → Period 2 Binary x
      exponent t x = T.rec (B.is-set _ _) (λ e → given e) (split t)
        where
        given : GroupEquiv Cube Binary → Period 2 Binary x
        given e = let v = invEq (fst e) x in
          subst (Period 2 Binary) (secEq (fst e) x) (send {n = 2} (GroupEquiv→GroupHom e) v
            (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v))))))

      split-six : Period 6 A₆ a₀ → (x : fst A₆) → Period 6 A₆ x
      split-six t x = multiply A₆ x 2 3 ∙ send {n = 2} include v (exponent t v)
        where
        v : fst Binary
        v = pos 3 ℤ[ A₆ ]· x , sym (multiply A₆ x 4 3) ∙ six x

      two : (z : fst Y) → Period 2 A₆ (fst post z)
      two z = T.rec (A.is-set _ _) (λ { (v , t) →
        cong (pos 2 ℤ[ A₆ ]·_) (sym (Post.natural 17 6 3 q 2 v ∙ cong (fst post) t))
        ∙ send {n = 2} E₅ (fst E₄ (fst (π'∘∙Hom 17 q) v))
          (image-four (fst (π'∘∙Hom 17 q) v)) }) (D.onto-double z)

      cancel : (z : fst A₆) → Period 2 A₆ z → isInKer E₆ (pos 3 ℤ[ A₆ ]· z) → z ≡ 1π' 20
      cancel z p e = sym (snd (inverse 2 3 1 1 refl) A₆ z p)
        ∙ cong (pos 1 ℤ[ A₆ ]·_) (sym (snd (inverse 2 3 1 1 refl) A₆ _ r))
        ∙ cong (pos 1 ℤ[ A₆ ]·_) (cong (pos 1 ℤ[ A₆ ]·_) (Injection.kernel _ e)
          ∙ rUnitℤ· A₆ (pos 1)) ∙ rUnitℤ· A₆ (pos 1)
        where
        r : Period 2 A₆ (pos 3 ℤ[ A₆ ]· z)
        r = sym (multiply A₆ z 2 3) ∙ multiply A₆ z 3 2
          ∙ cong (pos 3 ℤ[ A₆ ]·_) p ∙ rUnitℤ· A₆ (pos 3)

    module Test (t : Period 6 A₆ a₀) (z : fst Y) where
      abstract
        even : (x : fst A₆) → fst E₆ (fst post z) ≡ pos 2 ℤ[ FourteenOddDouble.A₇ ]· fst E₆ x →
          Period 252 Y z
        even x e = detects z (cancel (fst post z) (two z)
          (homPresℤ· E₆ (fst post z) (pos 3)
            ∙ cong (pos 3 ℤ[ FourteenOddDouble.A₇ ]·_) e
            ∙ sym (multiply FourteenOddDouble.A₇ (fst E₆ x) 3 2)
            ∙ send {n = 6} E₆ x (split-six t x)))

  abstract
    criterion : (h : S₊∙ 19 →∙ S₊∙ 10) (z : fst Y) →
      Z.With.B.Member h z → ¬ Period 252 Y z → Live
    criterion h z b n t = n (T.rec (ST.squash₂ _ _) (λ { (x , e) → Test.even t z x e })
      (Z.With.halves h z b))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η²)
open import ChosenCharts using (C; _⊕_)
open import PlaneExtension using (Line)
open import ThreeByThree using (Period)
open import FourteenOddDouble using (A₆; A₇)
open import FourteenSixExtension using (Binary; Live; cyclic)
open FourteenSixIntegral using (cyclic-chart)
open import FourteenthHopfAxis using (axis)
open import FiveJames using (extension)
import MatrixParity as M

import SixthSquareTransfer as Transfer

abstract
  primitive-value : M.Result
  primitive-value = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁
    (λ { (v , z , m , e) → M.On.from-member v z m h p e })
    (FifthMatrixZero.With.exists h p) }) extension

  six : Live
  six = T.rec (isProp¬ _) (λ { (z , m , e) → SixthZetaCriterion.criterion (η² 6 ∘∙ σ 3) z m e }) primitive-value

  seven : ¬ Period 12 A₇ axis
  seven = Transfer.forward six

  binary : T.∥ GroupEquiv Line Binary ∥₁
  binary = cyclic six

  twenty-six : T.∥ GroupEquiv (Line ⊕ C 3) A₆ ∥₁
  twenty-six = cyclic-chart six
