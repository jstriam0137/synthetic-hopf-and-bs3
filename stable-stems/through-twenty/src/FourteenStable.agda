{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenStable where

-- The integral fourteenth stable stem. Both generators are specified
-- and the fourfold Toda bracket singles out κ without indeterminacy.

private module RimStableImage where
  -- In the fourteenth stable stem, every element of order dividing
  -- three comes from the three-sphere. The four subgroups compared
  -- below are 4G, the doubles from S⁵, the image of S³, and G[3].
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Univalence using (hPropExt)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; inverse)
  open import StemSeven.JamesResidual using (module Cokernel)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import StemDescent using (Stable; OddZero; from-five)
  open import FourteenCircleImage using (E; G)
  open import RimShift using (E₄)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import ReadSuspensions using (on-map)
  open import SpectrumPairings using (read)
  open import FourteenSpectrumSigns using (module NuRight)
  open import RimAttachingLift using (b)
  open import RimCubicWitness using (right)
  import FourteenCircleThree as Circle
  import FourteenSpectrumNu as N
  import FourteenQuaternionicImage as Hopf
  import TernaryReversal
  import RimCubicDescent
  import SpectrumCharts as Spectrum
  open IsGroupHom

  ZeroThree : Type₀
  ZeroThree = (x : fst G) → fst E x ≡ 1π' 30

  private
    module A = GroupStr (snd Stable)
    comm = π'-comm 28 {A = S₊∙ 16}
    twice = Torsion.scale Stable comm 2
    module C = Cokernel E comm
    module Z = GroupStr (snd C.Q)
    module O = N.Out
    module B = N.A
    test = compGroupHom twice C.project
    k = compGroupHom from-five test
    r = compGroupHom O.to-base test

    abstract
      bottom : (v : π' 18 (S₊∙ 4)) → isInKer k (fst E₄ v)
      bottom v = C.kills _ (Hopf.double v)

      value : isInKer r N.value
      value = cong (fst r) (N.nu-action N.Eleven.generator)
        ∙ cong (fst test) (O.base (fst Hopf.by-ν N.Eleven.generator))
        ∙ C.kills _ (Hopf.top N.Eleven.generator)

      multiple : (n : ℕ) (u : fst (Spectrum.G 14 0)) → isInKer r u →
        isInKer r (pos n ℤ[ Spectrum.G 14 0 ]· u)
      multiple n u e = homPresℤ· r u (pos n)
        ∙ cong (pos n ℤ[ C.Q ]·_) e ∙ rUnitℤ· C.Q (pos n)

      all : (y : fst (Spectrum.G 11 3)) (x : fst (Spectrum.G 3 11)) →
        isInKer r (NuRight.product y x)
      all y x = cong (fst r) (N.reverse x y) ∙ presinv (snd r) _
        ∙ cong Z.inv (multiple (N.Third.coefficient x) _
          (multiple (N.Eleventh.coefficient y) _ (cong (fst r) (sym N.decompose) ∙ value)))
        ∙ GroupTheory.inv1g C.Q

    high = raise 15 12 13 b
    e = fst (read 3 11 21)
    t = fst (read 11 3 3)
    a = invEq e ∣ high ∣₂

    abstract
      final : fst (iterate 18 15 11) ∣ raise 15 12 3 b ∣₂ ≡ ∣ suspMap 28 high ∣₂
      final = sym (cong (fst (iterate 18 15 11)) (on-map 15 12 3 b)) ∙ on-map 15 12 14 b

      products : (x : π' 16 (S₊∙ 5)) → isInKer k (fst right x)
      products = ST.elim (λ _ → isProp→isSet (Z.is-set _ _)) λ u →
        let f = raise 15 4 11 u in let y = invEq t ∣ f ∣₂ in
        cong (fst test) (Post.natural 18 15 4 u 11 ∣ raise 15 12 3 b ∣₂
          ∙ cong (fst (π'∘∙Hom 29 f)) final ∙ sym (O.base ∣ f ∘∙ suspMap 28 high ∣₂))
        ∙ cong (fst r) (sym (NuRight.evaluate y a f high (secEq t _) (secEq e _)))
        ∙ all y a

  abstract
    double : (x : π' 19 (S₊∙ 5)) → isInIm E (pos 2 ℤ[ Stable ]· fst from-five x)
    double x = C.kernel _ (RimCubicDescent.By.descent k bottom products x)

    fourth : (x : fst Stable) → isInIm E (pos 4 ℤ[ Stable ]· x)
    fourth x = T.rec T.squash₁ (λ { (v , t) → subst (isInIm E)
      (cong (pos 2 ℤ[ Stable ]·_) t ∙ sym (multiply Stable x 2 2)) (double v) })
      (TernaryReversal.doubles x)

    image : (x : fst Stable) → isInIm E x ≡ Period 3 Stable x
    image x = hPropExt T.squash₁ (A.is-set _ _)
      (T.rec (A.is-set _ _) λ { (v , t) → cong (pos 3 ℤ[ Stable ]·_) (sym t) ∙ Circle.three v })
      (λ h → subst (isInIm E) (cong (x A.·_) h ∙ A.·IdR x) (fourth x))

    enough : ZeroThree → OddZero
    enough p x = T.rec (A.is-set _ _) (λ { (v , t) → sym t ∙ p v }) (double x)

    criterion : OddZero ≡ ZeroThree
    criterion = hPropExt (isPropΠ λ _ → A.is-set _ _) (isPropΠ λ _ → A.is-set _ _)
      (λ p x → sym (snd (inverse 3 4 1 1 refl) Stable _ (Circle.three x))
        ∙ cong (pos 1 ℤ[ Stable ]·_) (TernaryReversal.bound 2 p (fst E x))
        ∙ rUnitℤ· Stable (pos 1)) enough
  -- Integral, unstable formulation of the spanning assertion.
  module Five where
    open import CyclicStabilization using (combine)
    open import RimShift using () renaming (G to V)
    private
      module X = GroupStr (snd V)
      span = combine (π'-comm 17 {A = S₊∙ 5}) E₄ right
      module U = Cokernel span (π'-comm 17 {A = S₊∙ 5})
      module D = RimCubicDescent.By U.project
        (λ v → U.kills _ T.∣ (v , 1π' 16) ,
          cong (fst E₄ v X.·_) (pres1 (snd right)) ∙ X.·IdR _ ∣₁)
        (λ w → U.kills _ T.∣ (1π' 18 , w) ,
          cong (X._· fst right w) (pres1 (snd E₄)) ∙ X.·IdL _ ∣₁)

    abstract
      decompose : (x : fst V) →
        T.∥ Σ[ v ∈ π' 18 (S₊∙ 4) ] Σ[ w ∈ π' 16 (S₊∙ 5) ]
          (fst E₄ v X.· fst right w) ≡ x ∥₁
      decompose x = T.map (λ { ((v , w) , e) → v , w , e }) (U.kernel x (D.descent x))

private module ThirdStableZero where
  -- The 3-torsion in π₁₇(S³) is represented by composites in the
  -- third and eleventh stems. The product theorem actually kills
  -- every composite of those dimensions, independent of any order.

  private module ReadPairing where
    -- Read a vanishing spectrum pairing back on arbitrary representatives.
    -- No selected generators or uniform representatives are required.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; _∘∙_)
    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
    open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
    open import SuspensionComposition using (S)
    open import SpectrumPairings using (module Pair)

    module At (m n : ℕ) (B : Pointed₀) {F G H : Group₀}
      (left : GroupEquiv F (π'Gr (suc m) B))
      (right : GroupEquiv G (π'Gr n (S m)))
      (out : GroupEquiv (π'Gr (suc n) B) H) where
      private
        module P = Pair m n B left right out
        module A = GroupStr (snd H)
        r = fst left
        s = fst right
        t = fst out

      abstract
        evaluate : (f : S (suc m) →∙ B) (g : S n →∙ S m) →
          ∣ f ∘∙ suspMap n g ∣₂ ≡ invEq t (P.product (invEq r ∣ f ∣₂) (invEq s ∣ g ∣₂))
        evaluate f g = sym (retEq t _) ∙ cong (invEq t)
          (sym (P.evaluate _ _ f g (secEq r _) (secEq s _)))

        vanishes : ((x : fst F) (y : fst G) → P.product x y ≡ A.1g) →
          (f : S (suc m) →∙ B) (g : S n →∙ S m) → ∣ f ∘∙ suspMap n g ∣₂ ≡ 1π' (suc (suc n))
        vanishes zero f g = evaluate f g ∙ cong (invEq t) (zero _ _)
          ∙ IsGroupHom.pres1 (snd (invGroupEquiv out))

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (Period)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import SevenFibreHopf using (module Adj)
  open import ElevenEtaLift using (natural)
  open import SpectrumCharts using (from-base)
  open import SpectrumPairings using (read)
  open import ReadSuspensions using (on-map)
  open import FourteenCircleImage using (G; E; Stable)
  open import FourteenCircleThree using (three)
  open import FourteenDecomposables using (zero-3)
  open import FourteenThirdIntegral using (exponent)
  open import ThirdCubicImage using (lift)

  private
    module A = GroupStr (snd Stable)
    module P = ReadPairing.At 17 28 (S₊∙ 16) (read 3 11 11) (read 11 3 5) (from-base 14 0)
    adj = Adj.up (S₊∙ 2) 15

  abstract
    composites : (a : S₊∙ 5 →∙ Ω (S₊∙ 3)) (z : π' 16 (S₊∙ 5)) →
      fst E (fst adj (fst (π'∘∙Hom 15 a) z)) ≡ 1π' 30
    composites a = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let f = botᵣ {A = S₊∙ 2} 5 a in
      cong (fst E) (sym (natural {15} {4} (S₊∙ 2) u ∣ a ∣₂))
      ∙ Post.natural 16 5 2 f 13 ∣ suspMap 15 u ∣₂
      ∙ cong (fst (π'∘∙Hom 29 (raise 5 2 13 f))) (on-map 15 4 14 u)
      ∙ P.vanishes zero-3 (raise 5 2 13 f) (raise 15 4 13 u)

    ternary : (x : fst G) → Period 3 G x → fst E x ≡ 1π' 30
    ternary x h = T.rec (A.is-set _ _) (λ { (a , z , _ , _ , p) →
      cong (fst E) (sym p) ∙ composites a z }) (lift x h)

    -- Multiplication by ten projects to the 3-torsion and acts as
    -- the identity after stabilization.
    vanishes : (x : fst G) → fst E x ≡ 1π' 30
    vanishes x = sym (snd (inverse 3 10 1 3 refl) Stable (fst E x) (three x))
      ∙ cong (pos 1 ℤ[ Stable ]·_) (sym (homPresℤ· E x (pos 10))
        ∙ ternary (pos 10 ℤ[ G ]· x) (sym (multiply G x 3 10) ∙ exponent x))
      ∙ rUnitℤ· Stable (pos 1)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base)
open import ThreeByThree using (send; Period)
open import EighthClassification using (Klein)
open import KappaConstruction using (Kappa)
open import StemDescent using (Stable; ZeroImage; split-test; module Complete)
import StemDescent as D
open import FourteenBinary as B public using (σ²; κ)
import FourteenSpectrumMarks as Marks

module Rim = RimStableImage

abstract
  vanishes : ZeroImage
  vanishes = transport (sym split-test) (B.vanishes , Rim.enough ThirdStableZero.vanishes)

open Complete vanishes public using (chart; square; bracket)

abstract
  exponent : (x : fst Stable) → Period 2 Stable x
  exponent = D.exponent vanishes

  unique : (x : fst Stable) → Kappa x → x ≡ κ
  unique x b = B.unique x b (exponent x)

  kappa : fst (fst chart) ((0 , tt) , (1 , tt)) ≡ κ
  kappa = unique _ bracket

  singleton : isContr (Σ[ x ∈ fst Stable ] Kappa x)
  singleton = (κ , B.bracket) , λ z → Σ≡Prop (λ _ → T.squash₁)
    (sym (unique (fst z) (snd z)))

module Along {V : Group₀} (e : GroupEquiv Stable V) where
  equivalence : GroupEquiv Klein V
  equivalence = compGroupEquiv chart e
  square-at = fst (fst e) σ²
  kappa-at = fst (fst e) κ

  abstract
    first : fst (fst equivalence) ((1 , tt) , (0 , tt)) ≡ square-at
    first = cong (fst (fst e)) square

    second : fst (fst equivalence) ((0 , tt) , (1 , tt)) ≡ kappa-at
    second = cong (fst (fst e)) kappa

    twice : (x : fst V) → Period 2 V x
    twice x = subst (Period 2 V) (secEq (fst e) x)
      (send {n = 2} (GroupEquiv→GroupHom e) _ (exponent (invEq (fst e) x)))

module Sphere (k : ℕ) = Along (Stem.stabilize 14 k)

module Section (k : ℕ) where
  open Along (from-base 14 k) public
  abstract
    marked : Marks.At.Bracket k kappa-at
    marked = B.Section.marked k

    unique-at : (x : fst (G 14 k)) → Marks.At.Bracket k x → x ≡ kappa-at
    unique-at x b = B.Section.unique-at k x b (twice x)
