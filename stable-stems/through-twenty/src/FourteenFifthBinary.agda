{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFifthBinary where

-- The two independent binary coordinates on S⁵ are the parities of
-- the two summands in π₁₈(S⁷). The quaternionic projection detects
-- both, and multiplying the suspension by fifteen removes the odd part.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (suspend-composite-at)

private module FourteenBinaryDeath where
  -- A desuspension of the Whitehead product has the James value ν₅³.
  -- Compose with ν₁₄ to reach the unique nonzero involution on S³.
  -- This exhibits ε₃ν₁₁² in the kernel of double suspension.
  open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq; secEq; rCancelIsEquiv)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; module Post)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.FourthStem using (q)
  open import LowProducts using (ν)
  open import ThirdJamesMark using (module L)
  open import FourteenEpsilonAxis using (x; y; G; A; test)
  open import FourteenThirdBinary using (value; twice; cancel; H)
  open import ReflectingJamesReadout using (james; comparison)
  open import PrimaryImage using (V; primary; binary; killed)
  open import PrimaryEpsilon using (read; ε₆)
  open import PrimaryStable using (stable; epsilon; lifted)
  open import UnstableClient using (eleven-five)
  import MuClassification as M
  import MuProduct as Mu
  import NineProducts as P
  import StemSeven.EtaPre as Pre
  import NineSplitting as N
  import PrimarySurvival as C
  import PrimaryCosets as U
  import SplitKernel
  import NineClassification as Nine
  import NineQuotient as Q
  import EighthClassification as Eight
  open import Cubical.Data.Nat using (snotz)
  open IsGroupHom
  open S using (∣_∣₂)

  E² = iterate 16 2 2
  private
    module B = GroupStr (snd G)
    module D = GroupStr (snd A)
    module R = GroupStr (snd V)
    module Y = GroupStr (snd (Stem.G 9 0))
    module X = GroupStr (snd (π'Gr 13 (S₊∙ 3)))
    r = ν 0 ∘∙ (ν 3 ∘∙ ν 6)
    g = suspMap 6 q ∘∙ ν 3
    pre = Pre.With.At.by (ν 8) (S₊∙ 3)
    post = Pre.With.At.by (ν 8) (S₊∙ 5)
    test₁₄ = L.H james 12
    scale = Torsion.scale G (π'-comm 15 {A = S₊∙ 3}) 2

    abstract
      cube : fst stable ∣ r ∣₂ ≡ Mu.ν³
      cube = Post.natural 13 7 4 (ν 0) 6 ∣ ν 3 ∘∙ ν 6 ∣₂
        ∙ cong (fst (π'∘∙Hom 19 (ν 6))) (Post.natural 13 10 7 (ν 3) 6 ∣ ν 6 ∣₂)

      detects : (c : M.Candidate) → Mu.ν³ ≡ 1π' 20 → Empty.⊥
      detects c p = let e = Nine.stable c in snotz (sym (cong (λ z → fst (fst z))
        (sym (retEq (fst e) (GroupStr.1g (snd SplitKernel.Cube)))
          ∙ cong (invEq (fst e)) (pres1 (snd e) ∙ sym p ∙ sym (Mu.cube-axis c))
          ∙ retEq (fst e) SplitKernel.a₁)))

      mark : fst (fst eleven-five) (1 , tt) ≡ ∣ g ∣₂
      mark = choose (invEq (fst eleven-five) ∣ g ∣₂) (secEq (fst eleven-five) ∣ g ∣₂)
        where
        choose : (i : _) → fst (fst eleven-five) i ≡ ∣ g ∣₂ → fst (fst eleven-five) (1 , tt) ≡ ∣ g ∣₂
        choose (0 , _) t = Empty.rec (nz t)
          where
          nz : fst (fst eleven-five) (0 , tt) ≡ ∣ g ∣₂ → Empty.⊥
          nz z = T.rec Empty.isProp⊥ (λ c → detects c
            (sym cube ∙ cong (fst stable) (sym (cong ∣_∣₂ (∘∙-assoc (ν 0) (ν 3) (ν 6)))
            ∙ cong (fst (Pre.With.At.by (ν 5) (S₊∙ 5))) (sym z ∙ pres1 (snd eleven-five))
            ∙ pres1 (snd (Pre.With.At.by (ν 5) (S₊∙ 5)))) ∙ pres1 (snd stable))) M.exists
        choose (1 , _) t = t
        choose (2 , ())

      final : fst post ∣ r ∣₂ ≡ y
      final = cong ∣_∣₂
        (cong (_∘∙ ν 9) (sym (∘∙-assoc (ν 0) (ν 3) (ν 6)))
          ∙ ∘∙-assoc g (ν 6) (ν 9)
          ∙ cong (g ∘∙_) (sym (suspend-composite-at 12 15 (ν 5) (ν 8))))
        ∙ cong (fst test) (sym mark)

      readout : (v : fst V) → U.Lifts v → (c : M.Candidate) →
        fst stable (fst read (ε₆ R.· R.inv v)) ≡ Mu.ν³
      readout v p c = pres· (snd f) ε₆ (R.inv v)
        ∙ cong₂ Y._·_ (epsilon ∙ sym (P.complex c) ∙ P.sum c)
          (presinv (snd f) v ∙ cong Y.inv (lifted v p))
        ∙ sym (Y.·Assoc a b (Y.inv b)) ∙ cong (a Y.·_) (Y.·InvR b) ∙ Y.·IdR a ∙ Mu.cube-axis c
        where
        f : Cubical.Algebra.Group.Morphisms.GroupHom V (Stem.G 9 0)
        f = compGroupHom read stable
        a b : fst (Stem.G 9 0)
        a = fst (fst (Q.at-eleven c)) SplitKernel.a₁
        b = fst P.by-η Eight.ση

      project : (v : fst V) → U.Lifts v → fst test₁₄ (fst primary (ε₆ R.· R.inv v)) ≡ ∣ r ∣₂
      project v p = sym (retEq e a) ∙ cong (invEq e)
        (T.rec (Y.is-set (fst stable a) (fst stable (fst read (ε₆ R.· R.inv v)))) (λ u → C.On.stable james u (ε₆ R.· R.inv v)) comparison
          ∙ T.rec (Y.is-set (fst stable (fst read (ε₆ R.· R.inv v))) Mu.ν³) (readout v p) M.exists ∙ sym cube)
        ∙ retEq e ∣ r ∣₂
        where
        a : π' 14 (S₊∙ 5)
        a = fst test₁₄ (fst primary (ε₆ R.· R.inv v))
        e : π' 14 (S₊∙ 5) ≃ fst (Stem.G 9 0)
        e = fst stable , rCancelIsEquiv (fst stable) (fst (fst N.five)) (snd (fst N.stable)) (snd (fst N.five))

      match : (a : fst G) → fst H a ≡ y → Period 2 G a → a ≡ x
      match a p t = GroupTheory.·CancelR G (B.inv x) (cancel (a B.· B.inv x)
        (pres· (snd H) a (B.inv x) ∙ cong₂ D._·_ (p ∙ sym value) (presinv (snd H) x)
          ∙ D.·InvR _)
        (pres· (snd scale) a (B.inv x) ∙ cong₂ B._·_ t
          (presinv (snd scale) x ∙ cong B.inv twice ∙ GroupTheory.inv1g G)
        ∙ B.·IdR _) ∙ sym (B.·InvR x))

      commute : (a : π' 14 (S₊∙ 3)) →
        fst E² (fst pre a) ≡ fst (Pre.With.At.by (ν 10) (S₊∙ 5)) (fst PrimaryImage.E² a)
      commute = S.elim (λ _ → S.isSetPathImplicit) λ u → Post.natural 16 13 2 u 2 ∣ ν 9 ∣₂

      vanishes : (v : fst V) → U.Lifts v → isInKer E² x
      vanishes v p = cong (fst E²) (sym (match (fst pre a)
        (L.Right.natural 15 12 (ν 8) james a ∙ cong (fst post) (project v p) ∙ final)
        (send {n = 2} pre a (binary b)))) ∙ commute a
        ∙ cong (fst (Pre.With.At.by (ν 10) (S₊∙ 5))) (killed b)
        ∙ pres1 (snd (Pre.With.At.by (ν 10) (S₊∙ 5)))
        where
        b : fst V
        b = ε₆ R.· R.inv v
        a : π' 14 (S₊∙ 3)
        a = fst primary b

  abstract
    death : isInKer E² x
    death = T.rec (S.squash₂ _ _) (λ { (v , t) → vanishes v t }) U.exists

open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfKernel.Brunerie using (module Quaternionic)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import FourteenOddDouble using (A₃; A₄; A₅; E²; E₄; double; descend)
open import FourteenthFromFive using (triple)
open import FourteenEpsilonAxis using (x; y)
open import TorsionDrop using (Bound)
import SuspensionComposition
import FourteenOddDouble as O
import FourteenThirdBinary as B
import FourteenThirdIntegral as I
module Death = FourteenBinaryDeath using (death)
import StemSeven.EtaPre as Pre
import StemSeven.JamesSuspension as J
import FiveCoextensionSquare
import FifthParityBoundary as Test
import CyclicParityFactor as Parity
open IsGroupHom
open S using (∣_∣₂)

module Bit = Torsion A₅ (π'-comm 17 {A = S₊∙ 5}) 2
module P = Parity.Even (C 2) 251
private
  module A = GroupStr (snd A₃)
  module F = GroupStr (snd A₄)
  module G = GroupStr (snd A₅)
  module D = GroupStr (snd P.Reduced)
  module V = GroupStr (snd Test.V)
  module Y = GroupStr (snd FourteenEpsilonAxis.A)
  s = Torsion.scale A₃ (π'-comm 15 {A = S₊∙ 3}) 2
  r = Torsion.scale A₅ (π'-comm 17 {A = S₊∙ 5}) 15

  top = π'∘∙Hom 17 q
  chart₇ = All.eighteen-seven complete
  post = compGroupHom (GroupEquiv→GroupHom chart₇) top
  project₁ : GroupHom (DirProd Test.V A₃) Test.V
  project₁ = fst , makeIsGroupHom λ _ _ → refl
  project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (quaternionic 16))) project₁
  parity = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv chart₇)) P.reduce
  f = compGroupHom project parity

  abstract
    match : (a : fst A₃) → fst B.H a ≡ y → Period 2 A₃ a → a ≡ x
    match a p t = GroupTheory.·CancelR A₃ (A.inv x) (B.cancel (a A.· A.inv x)
      (pres· (snd B.H) a (A.inv x) ∙ cong₂ Y._·_ (p ∙ sym B.value) (presinv (snd B.H) x)
        ∙ Y.·InvR _)
      (pres· (snd s) a (A.inv x) ∙ cong₂ A._·_ t
        (presinv (snd s) x ∙ cong A.inv B.twice ∙ GroupTheory.inv1g A₃)
      ∙ A.·IdR _) ∙ sym (A.·InvR x))

    first : (a : fst A₃) → Period 2 A₃ a → isInKer E² a
    first a t = T.rec (G.is-set _ _) (Sum.rec
      (λ p → cong (fst E²) (B.cancel a p t) ∙ pres1 (snd E²))
      (λ p → cong (fst E²) (match a p t) ∙ Death.death)) (B.cases a)

    small : (v : fst A₅) → isInIm E² v → Period 15 A₅ v
    small v = T.rec (G.is-set _ _) λ { (a , t) → cong (fst r) (sym t)
      ∙ sym (homPresℤ· E² a (pos 15)) ∙ first _ (sym (multiply A₃ a 2 15) ∙ I.exponent a) }

    order : (v : fst A₄) → Period 2 A₅ (fst r (fst E₄ v))
    order v = sym (multiply A₅ (fst E₄ v) 2 15) ∙ multiply A₅ (fst E₄ v) 15 2
      ∙ small _ (double v)

    even : (a : fst P.Reduced) → Period 2 P.Reduced a
    even (i , j) = ≡-× (bit i) (bit j)
      where
      bit : (k : fst (C 2)) → Period 2 (C 2) k
      bit = ℤ/2-elim {A = Period 2 (C 2)} refl refl

    zero : (a : fst A₃) → isInKer f (fst (SuspensionComposition.iterate 16 2 1) a)
    zero a = cong (fst parity) (cong (fst project) (sym (cong (F._· fst e a) (pres1 (snd top)) ∙ F.·IdL _))
      ∙ cong fst (retEq (fst (quaternionic 16)) (V.1g , a))) ∙ pres1 (snd parity)
      where
      e : GroupHom A₃ A₄
      e = SuspensionComposition.iterate 16 2 1

    low : (v : S₊∙ 17 →∙ S₊∙ 6) (a : π' 6 (S₊∙ 3)) →
      isInKer f (fst (Pre.With.At.by v (S₊∙ 4)) (fst J.first a))
    low v = S.elim (λ _ → isProp→isSet (D.is-set _ _)) λ u →
      cong (fst f) (sym (cong ∣_∣₂ (suspend-composite-at 5 16 u v))) ∙ zero ∣ u ∘∙ v ∣₂

    square : (v : S₊∙ 17 →∙ S₊∙ 6) → isInKer f (fst (Pre.With.At.by v (S₊∙ 4)) Quaternionic.square)
    square v = FiveCoextensionSquare.Test.kills q chart P.Reduced
      (compGroupHom (Pre.With.At.by v (S₊∙ 4)) f) (low v) (even _)

    strip : (v : fst A₄) → isInKer f (pos 2 ℤ[ A₄ ]· v)
    strip v = homPresℤ· f v (pos 2) ∙ even (fst f v)

    top-parity : (v : fst P.Whole) → fst f (fst post v) ≡ fst P.reduce v
    top-parity v = cong (fst parity)
      (cong (fst project) (sym (cong (fst post v F.·_) (pres1 (snd e)) ∙ F.·IdR _))
        ∙ cong fst (retEq (fst (quaternionic 16)) (fst (fst chart₇) v , A.1g)))
      ∙ cong (fst P.reduce) (retEq (fst chart₇) v)
      where
      e : GroupHom A₃ A₄
      e = SuspensionComposition.iterate 16 2 1

  module Abs = Test.Test f strip square using (vanishes)

abstract
  bottom : (v : fst A₄) → Period 30 A₅ (fst E₄ v)
  bottom v = multiply A₅ (fst E₄ v) 2 15 ∙ order v

  upper : Bound 90 A₅
  upper v = multiply A₅ v 15 6 ∙ small _ (descend v)

map : GroupHom P.Whole Bit.group
fst map v = fst r (fst E₄ (fst post v)) , order (fst post v)
snd map = makeIsGroupHom λ a b → kerGroup≡ Bit.scale (pres· (snd (compGroupHom post (compGroupHom E₄ r))) a b)

private
  abstract
    two : (x : fst Bit.group) → Period 2 Bit.group x
    two a = kerGroup≡ Bit.scale (homPresℤ· incl a (pos 2) ∙ snd a)
      where
      incl : GroupHom Bit.group A₅
      incl = fst , makeIsGroupHom λ _ _ → refl

    detects : (v : fst P.Whole) → isInKer map v → isInKer P.reduce v
    detects v t = sym (top-parity v)
      ∙ sym (snd (inverse 2 15 1 7 refl) P.Reduced (fst f a) (even (fst f a)))
      ∙ D.·IdR _ ∙ sym (homPresℤ· f a (pos 15)) ∙ Abs.vanishes _
        (homPresℤ· E₄ a (pos 15) ∙ cong fst t)
      where
      a : fst A₄
      a = fst post v

    split : (v : fst Test.V) (a : fst A₃) →
      fst r (fst E₄ (fst (fst (quaternionic 16)) (v , a))) ≡ fst r (fst E₄ (fst top v))
    split v a = pres· (snd (compGroupHom E₄ r)) (fst top v) (fst (SuspensionComposition.iterate 16 2 1) a)
      ∙ cong (fst r (fst E₄ (fst top v)) G.·_) (small (fst E² a) T.∣ a , refl ∣₁)
      ∙ G.·IdR _

    onto : isSurjective map
    onto (z , period) = T.map (λ { (v , t) → represent v (t ∙ sym (G.·IdR _) ∙ snd (inverse 2 3 1 1 refl) A₅ z period) }) (triple z)
      where
      represent : (v : fst A₄) → fst E₄ v ≡ z → Σ[ w ∈ fst P.Whole ] fst map w ≡ (z , period)
      represent v t = invEq (fst chart₇) b , kerGroup≡ Bit.scale
        (cong (fst (compGroupHom top (compGroupHom E₄ r))) (secEq (fst chart₇) b)
          ∙ sym (split b a) ∙ cong (fst r) (cong (fst E₄) (secEq (fst (quaternionic 16)) v) ∙ t)
          ∙ sym (G.·IdR _) ∙ snd (inverse 2 15 1 7 refl) A₅ z period)
        where
        b : fst Test.V
        b = fst (invEq (fst (quaternionic 16)) v)
        a : fst A₃
        a = snd (invEq (fst (quaternionic 16)) v)

module Mark = P.For map two
binary : GroupEquiv (C 2 ⊕ C 2) Bit.group
binary = Mark.chart onto detects

abstract
  double-fifteen : (a : fst A₃) → Period 15 A₅ (fst E² a)
  double-fifteen a = small (fst E² a) T.∣ a , refl ∣₁
