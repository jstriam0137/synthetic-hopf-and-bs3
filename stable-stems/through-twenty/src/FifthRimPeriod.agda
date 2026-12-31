{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimPeriod where

-- The lift from π₁₈(S⁴) has stable period six. A generator for the
-- remaining quotient has stable period three by the Toda shuffle.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module FifthRimReadout where
  -- Adjunction sends the James-stage bracket to the negative of
  -- the marked bracket on S⁵. This gives a test for homomorphisms
  -- that vanish on Eπ₁₈(S⁴).
  open import Cubical.Foundations.Pointed
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
  open import StemSeven.JamesReading using (module M)
  open import StableStems.SeventhRange using (projection)
  open import RimShift using (J₂; G; E₄; module V)
  open import BetaOne using (α₁)
  open import SuspendedClasses using (normalize)
  import ThirdSquare as Square
  import BetaOne
  import FifthRimBracket as R
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import TodaAdjunction
  import InverseGenerator
  open ST using (∣_∣₂)

  module Br = Toda.Bracket (α₁ 0) (α₁ 3) (projection 2) using (Candidate; Member)
  module X = GroupStr (snd G)

  private
    module At (m : Square.Good) where
      open R.At m
      module P = Natural.Post M.read (M.bottom ∘∙ f) g h using (member)
      module Adj = TodaAdjunction.On {a = 16} {b = 9} {c = 6} (S₊∙ 4)
        (M.read ∘∙ (M.bottom ∘∙ f)) g h (α₁ 0) (α₁ 3) (projection 2) using (send)

      abstract
        first : ∣ botᵣ {A = S₊∙ 4} 7 (M.read ∘∙ (M.bottom ∘∙ f)) ∣₂ ≡ ∣ α₁ 0 ∣₂
        first = M.InDegree.realize-bottom 6 ∣ f ∣₂ ∙ Square.Good.raised m

        second : ∣ suspFun∙ (fst g) ∣₂ ≡ ∣ α₁ 3 ∣₂
        second = cong ∣_∣₂ (normalize 9 g)
          ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 7} 9)) (BetaOne.step 1) ∙ BetaOne.step 2

        third : ∣ suspFun∙ (fst h) ∣₂ ≡ ∣ projection 2 ∣₂
        third = cong ∣_∣₂ (normalize 16 h)

        read : (x : fst J₂) → U.Member x → Br.Member (X.inv (fst V.realize x))
        read x e = Adj.send first second third (fst (π'∘∙Hom 17 M.read) x) (P.member x e)

    module Z = InverseGenerator.Along {Square.Good} {fst J₂} {G} (fst V.realize)
      R.At.U.Member Br.Member Square.exists R.At.inhabited At.read using (descent; inhabited)

  abstract
    inhabited : T.∥ Br.Candidate ∥₁
    inhabited = Z.inhabited

    descent : {B : Group₀} (k : GroupHom G B)
      (bottom : (v : π' 18 (S₊∙ 4)) → isInKer k (fst E₄ v)) →
      ((x : fst G) → Br.Member x → isInKer k x) → (y : fst G) → isInKer k y
    descent k bottom = Z.descent k (λ m → R.At.descent m k bottom)

private module FifthRimTriple where
  -- Triple every value of ⟨α₁(5),α₁(8),σ₁₁⟩ after stabilization.
  -- Shift degree three around the defining system *before* suspending.
  -- The result factors through a seventh-stem map from S⁵, hence
  -- through the even part of the stable seventh stem.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
  open import SuspensionComposition using (raise; module Post; module Degree; module Along)
  open import FourteenthUpper using (from-five)
  open import FourteenthDescent using (Stable)
  open import FourteenthOctonion using (from-seven)
  open import BetaOne using (α₁; three)
  import FourteenthHopfAxis as Axis
  import NineSpectrumShuffle
  import MooreIncidence as M
  import TodaIndeterminacy
  import StemSeven.EtaPre as Pre
  open IsGroupHom

  private
    d = degree 4 3
    low = π'∘∙Hom 18 d
    pre = Pre.With.At.by (σ 2) (S₊∙ 5)
    module S = NineSpectrumShuffle.At d (α₁ 0) (α₁ 3) (σ 2)
    module B = TodaIndeterminacy.Spheres (α₁ 0) (α₁ 3) (σ 2) using (module K; agree)
    module A = GroupStr (snd Stable)

    abstract
      extra : T.∥ S.L.Left ∥₁
      extra = Iso.fun ST.PathIdTrunc₀Iso
        (M.Action.scale 3 6 (0 , refl) {3} d
          (pos 3 , refl , sym (pinchMultiple-class 4 3 (idfun∙ _))) ∣ α₁ 0 ∣₂ ∙ three 0)

      raised : ∣ raise 4 4 11 d ∣₂ ≡ pos 3 ℤ[ π'Gr 15 (S₊∙ 16) ]· ∣ idfun∙ _ ∣₂
      raised = Along.computes 4 4 11 d
        ∙ Degree.preserves 4 11 d (pos 3) (sym (pinchMultiple-class 4 3 (idfun∙ _)))

      natural : (x : π' 19 (S₊∙ 5)) → fst from-five (fst low x) ≡ pos 3 ℤ[ Stable ]· fst from-five x
      natural x = Post.natural 18 4 4 d 11 x ∙ M.Action.scale 14 28 (0 , refl) {3}
        (raise 4 4 11 d) (pos 3 , refl , raised) (fst from-five x)

      product : (v : π' 12 (S₊∙ 5)) → isInKer from-five (fst pre v)
      product = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst from-seven) (Post.natural 18 11 4 u 2 ∣ σ 3 ∣₂) ∙ Axis.product ∣ raise 11 4 2 u ∣₂

      compute : (p : S.L.Left) (q : S.R.Left) (r : S.R.Right) →
        pos 3 ℤ[ Stable ]· fst from-five (S.R.value q r) ≡ 1π' 30
      compute p q r = sym (natural _) ∙ sym (GroupTheory.invInv Stable _)
        ∙ cong A.inv (sym (presinv (snd from-five) _)
          ∙ cong (fst from-five) (sym (S.With.shuffle p q r (isConnectedSubtr 3 3 (sphereConnected 5))))
          ∙ product (S.L.value p q)) ∙ GroupTheory.inv1g Stable

  abstract
    triple : (x : π' 19 (S₊∙ 5)) → B.K.Member x → pos 3 ℤ[ Stable ]· fst from-five x ≡ 1π' 30
    triple x m = T.rec2 (A.is-set _ _) (λ { p (q , r , e) →
      cong (λ z → pos 3 ℤ[ Stable ]· fst from-five z) (sym e) ∙ compute p q r })
      extra (transport (sym (B.agree x)) m)

open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import FourteenthUpper using (from-five; six-from-five)
open import FourteenthDescent using (Stable)
open import FourteenQuaternionicAxis using (νd)
open import FourteenthFromFive using (binary-image)
open import FourteenCircleThree using (six)
open import RimShift using (G)

import TernaryReversal

private
  module A = GroupStr (snd Stable)
  k = compGroupHom from-five (Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 6)

Line : fst Stable → Type₀
Line z = T.∥ (z ≡ A.1g) ⊎ (z ≡ νd) ∥₁

abstract
  fifth : (x : fst G) → Period 6 Stable (fst from-five x)
  fifth = FifthRimReadout.descent k six (λ x m →
    multiply Stable (fst from-five x) 2 3
    ∙ cong (pos 2 ℤ[ Stable ]·_) (FifthRimTriple.triple x m) ∙ rUnitℤ· Stable (pos 2))

  period : (x : fst Stable) → Period 12 Stable x
  period = TernaryReversal.bound 6 fifth

  triple : (x : fst G) → Line (pos 3 ℤ[ Stable ]· fst from-five x)
  triple x = subst Line t (binary-image (pos 3 ℤ[ G ]· x) T.∣ 1 ,
    cong (pos 2 ℤ[ Stable ]·_) t ∙ sym (multiply Stable (fst from-five x) 2 3) ∙ fifth x ∣₁)
    where
    t : fst from-five (pos 3 ℤ[ G ]· x) ≡ pos 3 ℤ[ Stable ]· fst from-five x
    t = homPresℤ· from-five x (pos 3)

  sixth : (x : fst Stable) → Line (pos 6 ℤ[ Stable ]· x)
  sixth x = T.rec T.squash₁ (λ { (v , t) → subst Line t (binary-image v T.∣ 1 ,
    cong (pos 2 ℤ[ Stable ]·_) t ∙ sym (multiply Stable x 2 6) ∙ period x ∣₁) }) (six-from-five x)

  if-binary-zero : νd ≡ A.1g → (x : fst Stable) → Period 6 Stable x
  if-binary-zero p x = T.rec (A.is-set _ _) (Sum.rec (λ q → q) (_∙ p)) (sixth x)
