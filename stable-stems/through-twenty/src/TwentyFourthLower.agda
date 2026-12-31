{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFourthLower where

-- The exceptional bit of π₂₆ S⁹ and the four values from π₂₃ S³
-- leave at most eight elements in the suspension kernel on S⁴.

private module QuaternionicEvenComposite where
  -- Precomposing a class in ker E₄ ⊆ π₇ S⁴ by a suspension
  -- lands in the second coordinate if the target has exponent two.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int using (pos)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Sum.Base as Sum using ()
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfKernel.Brunerie using (module Quaternionic)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import UnstableClient using (quaternionic)
  import QuaternionicReadout as Q
  import StemSeven.EtaPre as Pre
  import StemSeven.Signs as Signs
  open IsGroupHom
  open ST using (∣_∣₂)
  module W = Quaternionic

  module At (n : ℕ) where
    A = π'Gr (suc n) (S₊∙ 4)
    B = π'Gr n (S₊∙ 3)
    E = suspMapπ'Hom {A = S₊∙ 3} n
    rise = suspMapπ'Hom {A = S₊∙ 6} n
    private
      module A = GroupStr (snd A)
      module B = GroupStr (snd B)
      module R = Q.At 5
      module S = Signs.At W.G
      G = π'Gr 6 (S₊∙ 7)
      a = ∣ idfun∙ (S₊∙ 7) ∣₂
      b = fst (quaternionic 5)
      y = snd (invEq b ∣ Q.w ∣₂)

      abstract
        resolve : ∣ Q.w ∣₂ ≡ GroupStr._·_ (snd W.G)
          (fst R.post (pos 2 ℤ[ G ]· a)) (fst R.E y)
        resolve = sym (secEq b ∣ Q.w ∣₂) ∙ cong (fst b)
          (≡-× (sym (R.formula _ ) ∙ Q.degree) refl)

      module By (g : S₊∙ (suc n) →∙ S₊∙ 6)
        (two : (z : fst A) → pos 2 ℤ[ A ]· z ≡ A.1g) where
        f = Pre.With.At.by g (S₊∙ 4)
        map = compGroupHom R.post f

        abstract
          suspended : (z : π' 6 (S₊∙ 3)) → isInIm E (fst f (fst R.E z))
          suspended = ST.elim (λ _ → isProp→isSet T.squash₁) λ z →
            T.∣ ∣ z ∘∙ g ∣₂ , cong ∣_∣₂ (suspend-composite-at 5 n z g) ∣₁

          oriented : isInIm E (fst f ∣ Q.w ∣₂)
          oriented = T.map (λ { (z , p) → z , p ∙ sym step }) (suspended y)
            where
            step : fst f ∣ Q.w ∣₂ ≡ fst f (fst R.E y)
            step = cong (fst f) resolve ∙ pres· (snd f) (fst R.post (pos 2 ℤ[ G ]· a)) (fst R.E y)
              ∙ cong (A._· fst f (fst R.E y)) (homPresℤ· map a (pos 2) ∙ two (fst map a))
              ∙ A.·IdL _

          square : isInIm E (fst f W.square)
          square = T.map (λ { (z , p) → Sum.rec
            (λ q → z , p ∙ cong (fst f) (sym q))
            (λ q → B.inv z , presinv (snd E) z ∙ cong A.inv p
              ∙ sym (presinv (snd f) ∣ Q.w ∣₂) ∙ cong (fst f) (sym q))
            (S.reverse Q.sign) }) oriented

          multiples : (v : fst W.G) → isInKer W.E v → isInIm E (fst f v)
          multiples v t = T.rec T.squash₁ (λ { (k , p) → T.map
            (λ { (z , q) → k ℤ[ B ]· z , homPresℤ· E z k ∙ cong (k ℤ[ A ]·_) q
              ∙ sym (homPresℤ· f W.square k) ∙ cong (fst f) p }) square })
            (W.kernel→multiple v t)

    abstract
      factors : ((z : fst A) → pos 2 ℤ[ A ]· z ≡ A.1g) →
        (g : S₊∙ (suc n) →∙ S₊∙ 6) → (v : fst W.G) → isInKer W.E v →
        isInIm E (fst (Pre.With.At.by g (S₊∙ 4)) v)
      factors two g = By.multiples g two

private module RelativeJamesLetter where
  -- On triple suspensions of order two the James boundary is read
  -- by a suspended-kernel class at the bottom. Divisibility in the
  -- comparison fibre suffices even without an integral lift.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import RelativeRoots using (Two; Halves; module Along)
  open import ThreeByThree using (send; Period)
  import StemSeven.EtaPre as P
  import EtaAdjointBoundary
  open S using (∣_∣₂)

  module At {X Y : Pointed₀} (n : ℕ) where
    R = S₊∙ (suc (suc (suc (suc n))))
    module On (h : Y →∙ Ω R) (j : X →∙ π'LES.fib h)
      (two : Two (π'Gr n X))
      (halves : Halves (π'Gr n (π'LES.fib j))) where
      module D = EtaAdjointBoundary.On {X = R} h
      module F = π'LES h
      module A = Along j n
      g = F.fib→A (suc n)
      module Given (onto : isSurjective (compGroupHom A.i g)) where
        module With {m : ℕ} (β : S₊∙ (suc m) →∙ S₊∙ (suc n))
          (kill : Period 2 (π'Gr (suc m) (S₊∙ (suc (suc n)))) ∣ suspMap m β ∣₂) where
          σ = suspMap (suc (suc m)) (suspMap (suc m) (suspMap m β))
          f = P.With.At.by β F.fib
          i = π'∘∙Hom (suc m) j
          u = ∣ idfun∙ R ∣₂

          abstract
            period : (a : fst A.B) → isInKer f (pos 2 ℤ[ A.B ]· a)
            period a = homPresℤ· f a (pos 2) ∙ orders a
              where
              orders : (a : fst A.B) → Period 2 (π'Gr (suc m) F.fib) (fst f a)
              orders = S.elim (λ _ → S.isSetPathImplicit) λ v →
                send {n = 2} (π'∘∙Hom (suc m) v) ∣ suspMap m β ∣₂ kill

            read : T.∥ Σ[ a ∈ fst A.A ] isInKer (compGroupHom A.i g) a ×
              (fst i (fst (P.With.At.by β X) a) ≡ fst (D.δ (suc m)) ∣ σ ∣₂) ∥₁
            read = T.map (λ { (a , z , t) → a , z ,
              P.With.commute β j a ∙ t ∙ sym (D.natural β u)
                ∙ cong (fst (D.δ (suc m))) (cong ∣_∣₂ (∘∙-idˡ σ)) })
              (A.At.relative two halves 2 halves f period g onto
                (fst (D.δ (suc n)) u) (D.zero (suc n) u))

private module TwentyFourthPassage where
  -- In π₂₆ S⁹ the kernel of one bit consists of suspensions
  -- all the way from S⁶. This identifies the part of the fourth
  -- boundary to which the bottom Whitehead square calculation applies.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import BinaryFlagChart using (Bit)
  open import SeventeenEighthPassage using (A₇; A₉; E²)
  open import SeventeenSixComparison using (E₆)
  open import SeventeenSixExponent using (high)
  import SeventeenSixComparison
  import SeventeenSeven as Seven
  import SevenRestriction as R
  import SevenFibreHopf
  import SelectedJamesPairs

  private
    module Last = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter
    module Previous = Last.Value isSetGroupHom (λ h _ → SevenFibreHopf.H h 22)
    module K = Seven.At.K

  tag : GroupHom A₉ Bit
  tag = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv Seven.comparison)) Seven.coordinate

  abstract
    previous : (w : fst A₇) → isInKer Seven.coordinate w → isInIm E₆ w
    previous w t = T.rec T.squash₁ (λ { (h , p , q) →
      SeventeenSixComparison.On.Given.exact h p high w (Seven.At.exponent w)
        (sym (cong (λ j → fst j w) q) ∙ K.Bit.forget w t) }) Previous.possible

    from-six : (x : fst A₉) → isInKer tag x → isInIm (compGroupHom E₆ E²) x
    from-six x t = let e = fst Seven.comparison ; w = invEq e x in
      T.map (λ { (u , q) → u , cong (fst E²) q ∙ sym (Seven.suspension w (K.Bit.forget w t))
        ∙ secEq e x }) (previous w t)

private module TwentyFourthRange where
  -- The sixth word suffices through comparison degree 27, since
  -- the next three cohomology columns vanish on both sides.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (isEquiv)
  open import Cubical.Foundations.Pointed
  open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
  open import Cubical.Data.Nat using (ℕ; suc; _^_; _+_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
  open import LoopDetection using (Mod)
  open import FibreCohomology using (fibre; down)
  open import FiveFibre using (James; Agreement)
  import FiveFibreCore
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  import FiveRestriction as R
  import FiveColumns
  import JamesSixteen
  import JamesTwentiethColumn
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import FiveRestriction using (U; V; module Extend)
  import FiveVanish as Five
  import FiveVanishNine as Nine
  import FifthJamesDegree as Old
  import OddJames as O
  import SuspensionColumns as Columns

  module Through (h : U → V) (A : AbGroup ℓ-zero) where
    private
      module C = Columns.For.On (S₊∙ 4) V
        (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
      module N = Nine.On A
      module O₄ = O.On A

      off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
        → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
      off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
        (sym (O₄.sphere 4 n)) q)

    abstract
      test : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
        → isEquiv (C.column 20) → isEquiv (C.column 24) → isEmbedding (Extend.compare A 27 h)
      test a b c d e = C.embedding 27 ((((Old.Through.through h A a b c d , e) ,
        off 21 (N.away 3 0 6 refl) (N.away 2 4 2 refl) (O₄.five 12)) ,
        off 22 (N.away 3 1 5 refl) (N.away 2 5 1 refl) (Five.On.degree A 6)) ,
        off 23 (N.away 3 2 4 refl) (N.away 2 6 0 refl) (O₄.five 13))

  import JamesSixthColumn
  import BinaryJamesRange

  module On (h : James) (p : Agreement h) where
    module F = π'LES h
    module I₀ = FiveFibre.On h p
    module G = π'LES I₀.j

    abstract
      high : Mod 2 G.fib 25
      high Z two = fibre (fst I₀.j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 25
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst I₀.j) (λ _ → refl) Z 26
          (Through.test (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)
            (JamesTwentiethColumn.On.twenty h p Z two)
            (JamesSixthColumn.On.twenty-four h p Z two)))) (pt F.fib)

    module Range = BinaryJamesRange.At (S₊∙ 4) (S₊∙ 8) h I₀.j (λ _ → refl) 21
      (isConnectedSubtr 4 3 I₀.connected) (BinaryJamesRange.below G.fib 24 1 high)

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read)
import StemThree.GroupImageBound as Image
open import StemThree.BoundTransfers using (fin-bound)
open import FiveFibre using (James; Agreement)
open import FiveJames using (extension)
open import OddSphereFiniteness using (module Odd)
open import SplitKernel using (Klein)
open import BinaryAscent using (Lower)
open import TwentyFourthBottom
open TwentyFourthPassage using (tag; from-six)
open import SeventeenEighthPassage using (A₉; E²)
open import SeventeenSixComparison using (E₆)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open QuaternionicEvenComposite using (module W)
import EtaFourFibre

import SeventeenSeven
import BinaryKernelBound

open IsGroupHom

module Kernel = BinaryKernelBound.At c₄ E₄
module On (h : James) (a : Agreement h) where
  open TwentyFourthRange.On h a using (module I₀)
  private
    module J = TwentyFourthRange.On.Range h a
    module X = J.L.With h I₀.j (λ _ → refl) 6
  module D = RelativeJamesLetter.At.On 5 h I₀.j
    (Chart.period 1 _ (second-stem 0)) (EtaFourFibre.On.halves₆ h a)

  abstract
    onto : isSurjective (compGroupHom X.include X.project)
    onto y = T.map (λ { (v , q) → v , isoFunInjective X.adj _ _ (sym (X.square v) ∙ q) })
      (W.suspension-onto (fst (J.L.Source.up 6) y))

  private module R = D.Given onto
  edge = D.D.δ 23

  module From (e : GroupEquiv Klein A₃) where
    module V = Given e
    left = compGroupHom E₃ J.i
    abstract
      hit : (y : fst (π'Gr 22 (S₊∙ 6))) →
        isInIm left (fst edge (fst (compGroupHom E₆ E²) y))
      hit = S.elim (λ _ → isProp→isSet T.squash₁) λ g →
        T.rec T.squash₁ (λ { (v , t , r) → T.map
          (λ { (b , q) → b , cong (fst J.i) q ∙ r })
          (QuaternionicEvenComposite.At.factors 22 V.two g v
            (X.square v ∙ cong (fst (J.L.Source.up 6)) t ∙ pres1 (snd (J.L.Source.up 6)))) })
          (R.With.read g (SeventeenSeven.At.exponent _))

      read : (x : fst A₉) → isInKer tag x → isInIm left (fst edge x)
      read x t = T.rec T.squash₁ (λ { (z , p) → T.map
        (λ { (b , q) → b , q ∙ cong (fst edge) p }) (hit z) }) (from-six x t)

      small : ImageBound 8 (fst edge)
      small = Image.extension edge tag {2} {4}
        (λ l f → fin-bound 2 l (λ i → fst tag (f i)))
        (image-via (kernel-read edge tag) (fst left) (λ { (x , t) → read x t })
          (source-bound (fst left) V.three))

      bound : Kernel.BoundAt 8
      bound = Kernel.compare J.i (J.Count.monic V.finite) 8 (fst edge)
        (λ _ x _ z → D.D.exact 23 (fst J.i x) (J.U.lower x ∙ cong (fst J.A.down) z
          ∙ pres1 (snd J.A.down))) small

      lower : Lower {A₅} 8 c₅
      lower = Kernel.via c₅ 8 8 bound (isFinSet→Discrete (Odd.finite 1 19)) V.four

abstract
  five : GroupEquiv Klein A₃ → Lower {A₅} 8 c₅
  five e = T.rec T.squash₁ (λ { (h , p) → On.From.lower h p e }) extension
