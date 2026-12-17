{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeImage where

-- A James comparison for π₁₃(S³) tested by any homomorphism
-- annihilated by a power of two. This avoids an exponent assumption
-- on π₁₃(S³) itself, which also has odd torsion.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isSurjective; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.FiniteFamilyBound using
  (ImageBound; isPropImageBound; image-via; precompose-surjection; source-bound)
open import StemThree.BoundTransfers using (fin-bound; image-precompose; group-equiv-bound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import NineJamesRange using (pow2)
open import LowClassification using (thirteen-five)
open import MuClassification using (C₂; K; Candidate; with-representative; module Charts)
open import HopfLiftDesuspension using (lift-over-sphere)
open import CyclicKernel using (product)
open import SmallTorsion using (module Powers)
open import TenthImage using (times-three; times-four; times-five; from-four; E₄)
open import TenthSuspensions using (A)
open import TenthDescent using (to-nine)
import QuaternionicImage as Q
import StemSeven.RimRunJames as Pairs
import JamesTest
import NineJamesHalves
import NineGeometricKernel as Kernel
import DivisibleImage

open IsGroupHom

E₂ = suspMapπ'Hom {A = S₊∙ 2} 11
η₂ = π'∘∙Hom 11 HopfMap
bottom = compGroupHom η₂ E₂

private
  module L = Adj (S₊∙ 2) 11
  module R = Adj (S₊∙ 4) 11

  abstract
    onto-hopf : isSurjective η₂
    onto-hopf = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      let u , p = lift-over-sphere 9 f in T.∣ ∣ u ∣₂ , cong ∣_∣₂ p ∣₁

-- The top James coordinate can be chosen geometrically on J₂(S²).
-- Its definition is independent of the extension to ΩS³.
module JamesLift where
  open import Cubical.HITs.Susp using (toSuspPointed)
  import JamesRimPrimaryLift as Stage
  import NineGeometricLift as Lift
  import LowDescent

  collapse = Stage.Q.A→B 11
  read = π'∘∙Hom 11 Stage.read-word
  unit = toSuspPointed (S₊∙ 4)
  entry = π'∘∙Hom 11 unit
  target = fst (fst thirteen-five) (1 , tt)
  Covers : fst (π'Gr 11 Stage.stage) → Type₀
  Covers z = fst LowDescent.Five.E₄ (fst collapse z) ≡ target
  Choice = Σ[ z ∈ fst (π'Gr 11 Stage.stage) ] Covers z

  ε′ : Choice → fst (A 3)
  ε′ c = fst L.up (fst read (fst c))

  abstract
    exists : T.∥ Choice ∥₁
    exists = T.rec T.squash₁ (λ { (v , e) →
      T.map (λ { (w , r) → w , cong (fst LowDescent.Five.E₄) r ∙ e }) (Lift.stage v) })
      (LowDescent.Five.onto target)

    marked : (h : JamesTest.James) (p : JamesTest.Agreement h) (c : Choice) →
      fst R.up (fst (π'∘∙Hom 11 h) (fst read (fst c))) ≡ target
    marked h p c = cong (fst R.up) (triangle (fst c)) ∙ sym (agree (fst collapse (fst c))) ∙ snd c
      where
      triangle : (z : fst (π'Gr 11 Stage.stage)) →
        fst (π'∘∙Hom 11 h) (fst read z) ≡ fst entry (fst collapse z)
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (sym (∘∙-assoc h Stage.read-word u) ∙ cong (_∘∙ u) p ∙ ∘∙-assoc unit Stage.collapse u)

      agree : (v : fst (π'Gr 11 (S₊∙ 4))) → fst LowDescent.Five.E₄ v ≡ fst R.up (fst entry v)
      agree = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (bot□ {A = S₊∙ 4} 11 u)

module Test {Y : Group₀} (f : GroupHom (A 3) Y) (r : ℕ)
  (kill : (x : fst (A 3)) → pos (pow2 r) ℤ[ Y ]· fst f x ≡ GroupStr.1g (snd Y)) where
  private
    module V = GroupStr (snd Y)
    output = compGroupHom L.up f

  module With (h : JamesTest.James) (p : JamesTest.Agreement h) where
    private
      module P = NineJamesHalves.On h p
      module F = P.F
      module G = P.G
      i = G.A→B 11
      d = G.B→fib 10
      j = F.fib→A 11
      read = compGroupHom j output
      open import Cubical.Homotopy.Loopspace using (Ω)
      B : Group₀
      B = π'Gr 11 (Ω (S₊∙ 3))
      module B = GroupStr (snd B)
      module Z = GroupStr (snd (π'Gr 12 (S₊∙ 5)))
      H : GroupHom B (π'Gr 12 (S₊∙ 5))
      H = compGroupHom (F.A→B 11) R.up

    abstract
      boundary-onto : isSurjective d
      boundary-onto x = G.Ker-fib→A⊂Im-B→fib 10 x
        (P.injective₁₁ _ (G.Im-fib→A⊂Ker-A→B 10 _ T.∣ x , refl ∣₁))

      two : ImageBound 2 (fst (F.A→B 11))
      two = image-precompose (λ x → x) (fst (F.A→B 11))
        (group-equiv-bound (GroupIso→GroupEquiv (invGroupIso R.adj))
          (group-equiv-bound thirteen-five (fin-bound 2)))

    private
      module Exact = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 10) boundary-onto P.halves₁₁

      abstract
        triangle : (a : fst (A 2)) → fst E₂ a ≡ fst L.up (fst j (fst i a))
        triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (bot□ {A = S₊∙ 2} 11 u)
          ∙ cong (fst L.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    abstract
      -- Only the image under f is required to lift across E₂.
      factor : (x : fst (π'Gr 11 F.fib)) → T.∥ Σ[ a ∈ fst (A 2) ] fst f (fst E₂ a) ≡ fst read x ∥₁
      factor x = T.map (λ { (a , y , e) → a ,
        cong (fst f) (triangle a) ∙ sym (V.·IdR _)
        ∙ cong (fst read (fst i a) V.·_)
          (sym (homPresℤ· read y (pos (pow2 r)) ∙ kill (fst L.up (fst j y))))
        ∙ sym (pres· (snd read) _ _) ∙ cong (fst read) e }) (Exact.At.decompose r x)

      bound : (m : ℕ) → ImageBound m (fst (compGroupHom bottom f)) →
        ImageBound (2 * m) (fst f)
      bound m b = precompose-surjection (fst f) (fst L.up)
        (λ x → T.∣ Iso.inv (fst L.adj) x , Iso.sec (fst L.adj) x ∣₁)
        (extension-from-lift output (F.A→B 11) (fst j) two (F.Ker-A→B⊂Im-fib→A 11)
          (image-via (fst read) (fst (compGroupHom E₂ f)) factor
            (precompose-surjection (fst (compGroupHom E₂ f)) (fst η₂) onto-hopf b)))

      -- Subtract a top lift if necessary. Only its image under the
      -- chosen homomorphism enters the argument.
      lower : (c : JamesLift.Choice) → isInKer f (JamesLift.ε′ c) →
        (x : fst (A 3)) → isInIm (compGroupHom bottom f) (fst f x)
      lower c erased x = T.rec T.squash₁ (λ { (w , e) →
        T.rec T.squash₁ (λ { (a , q) → T.map (λ { (z , s) → z ,
          cong (fst (compGroupHom E₂ f)) s ∙ q ∙ cong (fst output) e
          ∙ same }) (onto-hopf a) }) (factor w) })
        (F.Ker-A→B⊂Im-fib→A 11 adjusted zero)
        where
        y : fst B
        y = Iso.inv (fst L.adj) x
        choose : (a : fst C₂) → Σ[ v ∈ fst B ]
          (fst H v ≡ fst (fst thirteen-five) a) × (fst output v ≡ V.1g)
        choose = ℤ/2-elim {A = λ a → Σ[ v ∈ fst B ]
          (fst H v ≡ fst (fst thirteen-five) a) × (fst output v ≡ V.1g)}
          (B.1g , pres1 (snd H) ∙ sym (pres1 (snd thirteen-five)) , pres1 (snd output))
          (fst JamesLift.read (fst c) , JamesLift.marked h p c , erased)
        witness : Σ[ v ∈ fst B ]
          (fst H v ≡ fst (fst thirteen-five) (invEq (fst thirteen-five) (fst H y))) × (fst output v ≡ V.1g)
        witness = choose (invEq (fst thirteen-five) (fst H y))
        adjusted : fst B
        adjusted = y B.· B.inv (fst witness)
        zero : isInKer (F.A→B 11) adjusted
        zero = sym (Iso.ret (fst R.adj) _)
          ∙ cong (fst R.down) (pres· (snd H) y _ ∙ cong (fst H y Z.·_)
            (presinv (snd H) _ ∙ cong Z.inv (fst (snd witness) ∙ secEq (fst thirteen-five) _))
            ∙ Z.·InvR _) ∙ pres1 (snd R.down)
        same : fst output adjusted ≡ fst f x
        same = pres· (snd output) y _ ∙ cong (fst output y V.·_)
          (presinv (snd output) _ ∙ cong V.inv (snd (snd witness)) ∙ GroupTheory.inv1g Y)
          ∙ V.·IdR _ ∙ cong (fst f) (Iso.sec (fst L.adj) x)

  abstract
    bound : (m : ℕ) → ImageBound m (fst (compGroupHom bottom f)) →
      ImageBound (2 * m) (fst f)
    bound m b = T.rec (isPropImageBound (2 * m) (fst f)) (λ { (h , p) → With.bound h p m b }) Pairs.extension

    eight : ImageBound 8 (fst f)
    eight = bound 4 (source-bound (fst (compGroupHom bottom f))
      (T.rec (StemThree.FiniteFamilyBound.isPropBound _ _)
        (λ e → group-equiv-bound e (product (fin-bound 2) (fin-bound 2))) MuClassification.twelve-three))

    -- The first axis of π₁₂(S³) is the suspended Hopf image b.
    -- If f kills E₂(η₂ b), the μ₃ coordinate alone survives here.
    lower-two : isInKer f (fst bottom Kernel.b) → ImageBound 2 (fst (compGroupHom bottom f))
    lower-two p = T.rec (isPropImageBound 2 (fst (compGroupHom bottom f))) reduce MuClassification.exists
      where
      reduce : Candidate → ImageBound 2 (fst (compGroupHom bottom f))
      reduce c = precompose-surjection (fst (compGroupHom bottom f)) (fst e)
        (λ x → T.∣ invEq e x , secEq e x ∣₁)
        (image-via (fst g) (λ b → fst g ((0 , tt) , b))
          (λ { (a , b) → T.∣ b , drop a b ∣₁ }) (source-bound (λ b → fst g ((0 , tt) , b)) (fin-bound 2)))
        where
        t : MuClassification.SplitCharts
        t = fst (with-representative c)
        e : fst K ≃ fst (π'Gr 11 (S₊∙ 3))
        e = fst (Charts.twelve-three t)
        g : GroupHom K Y
        g = compGroupHom (GroupEquiv→GroupHom (Charts.twelve-three t)) (compGroupHom bottom f)
        drop : (a b : fst C₂) → fst g ((0 , tt) , b) ≡ fst g (a , b)
        drop = ℤ/2-elim {A = λ a → (b : fst C₂) → fst g ((0 , tt) , b) ≡ fst g (a , b)}
          (λ _ → refl)
          (ℤ/2-elim {A = λ b → fst g ((0 , tt) , b) ≡ fst g ((1 , tt) , b)}
            (sym (cong (fst (compGroupHom bottom f)) (Charts.mark t) ∙ p ∙ sym (pres1 (snd g))))
            (sym (pres· (snd g) ((1 , tt) , (0 , tt)) ((0 , tt) , (1 , tt))
              ∙ cong (V._· fst g ((0 , tt) , (1 , tt)))
                (cong (fst (compGroupHom bottom f)) (Charts.mark t) ∙ p)
              ∙ V.·IdL _)))

    four : isInKer f (fst bottom Kernel.b) → ImageBound 4 (fst f)
    four p = bound 2 (lower-two p)

    two : isInKer f (fst bottom Kernel.b) → (c : JamesLift.Choice) →
      isInKer f (JamesLift.ε′ c) → ImageBound 2 (fst f)
    two p c q = T.rec (isPropImageBound 2 (fst f)) (λ { (h , e) →
      image-via (fst f) (fst (compGroupHom bottom f)) (With.lower h e c q) (lower-two p) }) Pairs.extension

-- ImageBound concerns arbitrary finite subfamilies. Label four
-- successive powers in the source to get a period of 1, 2 or 3 for
-- the chosen image point, hence the uniform annihilator 6.
abstract
  six : {X Y : Group₀} (f : GroupHom X Y) → ImageBound 3 (fst f) →
    (x : fst X) → pos 6 ℤ[ Y ]· fst f x ≡ GroupStr.1g (snd Y)
  six {X} {Y} f small x = T.rec (GroupStr.is-set (snd Y) _ _) (λ { (c , p) →
    divide (short-period 3 (c , λ i j q →
      sym (homPresℤ· f x (pos (fst i))) ∙ p i j q ∙ homPresℤ· f x (pos (fst j)))) })
    (small 4 (λ i → pos (fst i) ℤ[ X ]· x))
    where
    open Powers Y (fst f x)
    divide : ShortPeriod 3 → Period 6
    divide ((0 , _) , p) = multiple 6 1 p
    divide ((1 , _) , p) = multiple 3 2 p
    divide ((2 , _) , p) = multiple 2 3 p

module AtNine (odd : ImageBound 3 (times-five 8)) where
  private
    scale = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9})
    h = compGroupHom to-nine (scale 8)
    f = compGroupHom Q.E₃ (compGroupHom from-four (scale 9))
    module M = GroupStr (snd (A 9))

  abstract
    exponent : (x : fst (A 3)) → pos 16 ℤ[ A 9 ]· times-three 9 x ≡ M.1g
    exponent x = sym (multiply (A 9) y 16 9)
      ∙ multiply (A 9) y 18 8 ∙ multiply (A 9) (fst h z) 3 6
      ∙ cong (pos 3 ℤ[ A 9 ]·_) (six h odd z) ∙ rUnitℤ· (A 9) (pos 3)
      where
      z : fst (A 5)
      z = fst E₄ (fst Q.E₃ x)
      y : fst (A 9)
      y = fst to-nine z

  module Bound = Test f 4 exponent

  abstract
    eight : ImageBound 8 (times-three 9)
    eight = Bound.eight

    four : times-three 9 (fst bottom Kernel.b) ≡ M.1g → ImageBound 4 (times-three 9)
    four = Bound.four

import TenthKernels as K₁₀
import TenthSuspensions as E
open import UnstableClient using (fourteen-seven; quaternionic)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.GroupImageBound using (extension)

private
  module Top = Chart 119 Q.B fourteen-seven
  module N = GroupStr (snd (A 10))
  module M = GroupStr (snd (A 9))
  σ′ = Top.generator
  post = UnstableClient.Q.post 12

qσ′ : fst (A 4)
qσ′ = fst post σ′

-- Account for the entire kernel of the next suspension using at most
-- two labels, even if its marked element has not been detected.
abstract
  before-nine : {X : Group₀} (f : GroupHom X (A 9)) (k : ℕ) →
    ImageBound k (fst (compGroupHom f E.E₉)) → ImageBound (k * 2) (fst f)
  before-nine f k small = extension f (compGroupHom f E.E₉) {m = k} {n = 2} small
    (image-via (λ z → fst f (fst z)) (fst K₁₀.K₉.hom)
      (λ { (x , e) → transport (K₁₀.K₉.kernel (fst f x)) e })
      (source-bound (fst K₁₀.K₉.hom) (fin-bound 2)))

-- If the quaternionic axis vanishes, only the suspended S³
-- coordinate remains. This test is performed after passing to S¹⁰.
module AtTen (odd : ImageBound 3 (times-five 8)) where
  private
    scale = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 9
    h = compGroupHom from-four scale

  four = compGroupHom h E.E₉
  three = compGroupHom Q.E₃ four

  abstract
    exponent : (x : fst (A 3)) → pos 16 ℤ[ A 10 ]· fst three x ≡ N.1g
    exponent x = sym (homPresℤ· E.E₉ (times-three 9 x) (pos 16))
      ∙ cong (fst E.E₉) (AtNine.exponent odd x) ∙ pres1 (snd E.E₉)

  module Bound = Test three 4 exponent

  module Forget (q : isInKer four qσ′) where
    abstract
      vanishes : (b : fst Q.B) → isInKer four (fst post b)
      vanishes b = cong (fst t) (sym (Top.generates b))
        ∙ homPresℤ· t σ′ k ∙ cong (k ℤ[ A 10 ]·_) q ∙ rUnitℤ· (A 10) k
        where
        t : GroupHom Q.B (A 10)
        t = compGroupHom post four
        k : Cubical.Data.Int.Base.ℤ
        k = pos (fst (invEq (fst fourteen-seven) b))

      lower : (x : fst (A 4)) → isInIm three (fst four x)
      lower x = T.∣ snd z , sym (sym (cong (fst four) (secEq e x))
        ∙ cong (fst four) (UnstableClient.Q.formula 12 (fst z) (snd z))
        ∙ pres· (snd four) _ _ ∙ cong (N._· fst three (snd z)) (vanishes (fst z))
        ∙ N.·IdL _) ∣₁
        where
        e : (fst Q.B × fst (A 3)) ≃ fst (A 4)
        e = fst (quaternionic 12)
        z : fst Q.B × fst (A 3)
        z = invEq e x

      estimate : (k : ℕ) → ImageBound k (fst three) → ImageBound (k * 2) (times-four 9)
      estimate k b = before-nine h k (image-via (fst four) (fst three) lower b)

      reduce : isInKer three (fst bottom Kernel.b) → (c : JamesLift.Choice) →
        isInKer three (JamesLift.ε′ c) → ImageBound 4 (times-four 9)
      reduce p c e = estimate 2 (Bound.two p c e)

-- The first Hopf axis at the bottom is already a multiple of the
-- quaternionic summand after passing to S¹⁰.
module Products where
  open import StableStems.SeventhRange using (projection-stabilizes) renaming (projection to σ)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fourth-stem)
  open import LowProducts using (η; ν; module Product; η³≡12ν)
  open import SuspensionComposition using (iterate; module Post)
  open import StemSeven.FourthStem using (q)
  open import BS3OctonionicProjection using (projection; spherical)
  open import SplitKernel using (a₁; a₂)
  open import UnstableClient using (thirteen-seven)
  open import NineClassification using (stable; module Coordinates)
  open import MuProduct using (ν³; σ·η²; cube-axis; sigma-axis; module Triple)
  open import OctonionicSquare using (δ)
  import StemSeven.NormalForm as Form
  import EtaSigma
  import NineKernel
  import StemSeven.EtaPre
  import FiveClassification as Five
  import HopfCoordinates as Charts₉

  private
    module Carry = Form.On projection spherical
    module Flip = Product 8 10 (η 7) (σ 2)
    module Std = Product 8 16 (σ 1) (η 14)
    module G = GroupStr (snd (Stem.G 9 0))
    module U = GroupStr (snd Five.A₄)
    module V = GroupStr (snd (A 10))
    E₃ = suspMapπ'Hom {A = S₊∙ 3} 11
    left = π'∘∙Hom 19 (η 7)
    by-ν = π'∘∙Hom 19 (ν 5)
    νσ : fst (A 10)
    νσ = ∣ ν 5 ∘∙ σ 4 ∣₂

    abstract
      on-four : (c : Candidate) → fst (fst (Five.at-four c)) a₂ ≡ fst E₃ Kernel.b
      on-four c = Charts.quaternionic t (0 , tt) ((1 , tt) , (0 , tt))
        ∙ UnstableClient.Q.formula 11 (fst (fst thirteen-seven) (0 , tt))
          (fst (fst (Charts.twelve-three t)) ((1 , tt) , (0 , tt)))
        ∙ cong₂ U._·_ (cong (fst (UnstableClient.Q.post 11))
          (pres1 (snd thirteen-seven)) ∙ pres1 (snd (UnstableClient.Q.post 11)))
          (cong (fst E₃) (Charts.mark t)) ∙ U.·IdL _
        where
        t : MuClassification.SplitCharts
        t = fst (with-representative c)

      marked : (c : Candidate) → fst (iterate 11 2 8) Kernel.b ≡ ν³ G.· σ·η²
      marked c = cong (fst (iterate 12 3 7)) (sym (on-four c))
        ∙ cong (fst NineKernel.stable) (sym (Charts₉.from-six c a₂))
        ∙ Coordinates.double c ((0 , tt) , a₂)
        ∙ pres· (snd (stable c)) a₁ a₂ ∙ cong₂ G._·_ (cube-axis c) (sigma-axis c)

      zero : fst left ν³ ≡ V.1g
      zero = cong ∣_∣₂ (sym (∘∙-assoc (η 7) (ν 6) (ν 9 ∘∙ ν 12)))
        ∙ cong (ST.map (_∘∙ (ν 9 ∘∙ ν 12)))
          (isContr→isProp (fourth-stem 4) ∣ η 7 ∘∙ ν 6 ∣₂ (1π' 14))
        ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

      swap₁ : ∣ η 8 ∘∙ σ 3 ∣₂ ≡ ∣ σ 2 ∘∙ η 15 ∣₂
      swap₁ = Flip.image EtaSigma.commute 1 ∙ sym (Std.stabilize 1)

      swap₂ : ∣ η 9 ∘∙ σ 4 ∣₂ ≡ ∣ σ 3 ∘∙ η 16 ∣₂
      swap₂ = Flip.image EtaSigma.commute 2 ∙ sym (Std.stabilize 2)

      cube : ∣ (η 7 ∘∙ η 8) ∘∙ η 9 ∣₂ ≡ pos 12 ℤ[ Stem.G 3 5 ]· ∣ ν 5 ∣₂
      cube = Triple.suspend 4 5 6 7 (η 2) (η 3) (η 4) (ν 0) (pos 12)
        (cong ∣_∣₂ (∘∙-assoc (η 2) (η 3) (η 4)) ∙ η³≡12ν) 5

      slide : fst left σ·η² ≡ ∣ ((η 7 ∘∙ η 8) ∘∙ η 9) ∘∙ σ 4 ∣₂
      slide = cong (fst left) (cong ∣_∣₂ (sym (∘∙-assoc (σ 2) (η 15) (η 16)))
          ∙ cong (ST.map (_∘∙ η 16)) (sym swap₁)
          ∙ cong ∣_∣₂ (∘∙-assoc (η 8) (σ 3) (η 16))
          ∙ cong (ST.map (η 8 ∘∙_)) (sym swap₂))
        ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 7) (η 8) (η 9 ∘∙ σ 4))
          ∙ sym (∘∙-assoc (η 7 ∘∙ η 8) (η 9) (σ 4)))

      twelve : fst left σ·η² ≡ pos 12 ℤ[ A 10 ]· νσ
      twelve = slide ∙ cong (fst pre) cube ∙ homPresℤ· pre ∣ ν 5 ∣₂ (pos 12)
        where
        pre : GroupHom (Stem.G 3 5) (A 10)
        pre = StemSeven.EtaPre.With.At.by (σ 3) (S₊∙ 10)

      carry : fst (iterate 13 6 6) δ ≡ pos 2 ℤ[ Stem.G 7 4 ]· ∣ σ 4 ∣₂
      carry = cong (fst (iterate 15 8 4)) Carry.read-carry
        ∙ homPresℤ· (iterate 15 8 4) ∣ σ 0 ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ Stem.G 7 4 ]·_) (projection-stabilizes 4)

  abstract
    double-product : fst (iterate 13 3 6) (fst post δ) ≡ pos 2 ℤ[ A 10 ]· νσ
    double-product = Post.natural 13 6 3 q 6 δ
      ∙ cong (fst by-ν) carry ∙ homPresℤ· by-ν ∣ σ 4 ∣₂ (pos 2)

    reduction : fst (iterate 12 2 7) (fst bottom Kernel.b) ≡
      pos 6 ℤ[ A 10 ]· fst (iterate 13 3 6) (fst post δ)
    reduction = Post.natural 11 2 1 HopfMap 8 Kernel.b
      ∙ cong (fst left) (T.rec (G.is-set _ _) marked MuClassification.exists)
      ∙ pres· (snd left) ν³ σ·η² ∙ cong₂ V._·_ zero twelve ∙ V.·IdL _
      ∙ multiply (A 10) νσ 6 2 ∙ cong (pos 6 ℤ[ A 10 ]·_) (sym double-product)

-- The two remaining tests live on S¹⁰. The first removes both
-- qσ′ and the first Hopf axis. One choice of ε′ suffices for the second.
module Reduction (odd : ImageBound 3 (times-five 8))
  (q : isInKer (AtTen.four odd) qσ′) where
  private
    module C = AtTen odd
    module F = C.Forget q
    scale = Torsion.scale (A 10) (π'-comm 18 {A = S₊∙ 10}) 9
    open import OctonionicSquare using (δ)

  abstract
    first : isInKer C.three (fst bottom Kernel.b)
    first = homPresℤ· E.E₉ (fst from-four (fst Q.E₃ (fst bottom Kernel.b))) (pos 9)
      ∙ cong (fst scale) Products.reduction
      ∙ homPresℤ· scale _ (pos 6)
      ∙ cong (pos 6 ℤ[ A 10 ]·_) (sym (homPresℤ· E.E₉ (fst from-four (fst post δ)) (pos 9))
          ∙ F.vanishes δ)
      ∙ rUnitℤ· (A 10) (pos 6)

    eight : ImageBound 8 (times-four 9)
    eight = F.estimate 4 (C.Bound.four first)

    two : (c : JamesLift.Choice) → isInKer C.three (JamesLift.ε′ c) → ImageBound 2 (fst C.four)
    two c e = image-via (fst C.four) (fst C.three) F.lower (C.Bound.two first c e)

    four : (c : JamesLift.Choice) → isInKer C.three (JamesLift.ε′ c) → ImageBound 4 (times-four 9)
    four = F.reduce first
