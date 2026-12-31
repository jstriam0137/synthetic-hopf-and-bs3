{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarEight where

-- The marked Toda value in the binary summand has order exactly
-- eight. The upper bound holds for every member of the bracket.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module EighteenExponent where
  -- An order-eight representative of the h₂h₄ axis bounds the
  -- exponent of the entire separated image. Starting at the next
  -- layer, three doublings suffice: layers 3 and 4, then layer 10.
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Fin.Properties using (isPropFin1)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemThree.FiniteFamilyBound using (ImageBound)
  open import DyadicPowers using (module Op)
  open import TowerEstimate using (Separated)
  open import TowerImage using (Zero; module Through)
  open import DyadicPowers using (dyadic)
  open import EighteenProductBound using (X; S; module In)
  open import StableTower
  open import NuStarAxis using (module Bracket)
  import DyadicPowers
  import StableTimeline
  import NuStarAxis
  import SixteenSource
  import EighteenEstimate
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module A = DyadicPowers.At (Group→AbGroup X (π'-comm 62 {A = S}))
    module Small {D H : Group₀} (q : GroupHom D H) where
      pair : fst D → Fin 2 → fst D
      pair x (0 , _) = Op.1g D
      pair x (1 , _) = x
      pair x (suc (suc _) , ())

      trivial : ImageBound 1 (fst q) → Zero q
      trivial b x = T.rec (Op.is-set H _ _) (λ { (lab , ctrl) →
        ctrl fone fzero (isPropFin1 _ _) ∙ pres1 (snd q) }) (b 2 (pair x))

  module For {G : Group₀} (f : GroupHom X G) (sep : Separated f)
    (period : (v : fst X) → Bracket.InBracket v → dyadic G 3 (fst f v) ≡ Op.1g G) where
    private
      h : ℕ → GroupHom X G
      h k = compGroupHom (A.mul k) f

      abstract
        step : {D H : Group₀} (k : ℕ) (p : GroupHom D H) (q : GroupHom H X) →
          ((x : fst H) → isInIm p (Op.twice H x)) →
          Zero (compGroupHom (compGroupHom p q) (h k)) →
          Zero (compGroupHom q (h (suc k)))
        step k p q lifts z x = T.rec (Op.is-set G _ _) (λ { (u , e) →
          cong (fst f) (sym (A.step k (fst q x)))
          ∙ cong (fst (h k)) (sym (pres· (snd q) x x) ∙ cong (fst q) (sym e)) ∙ z u }) (lifts x)

      module Over (t : T₁₂) where
        open StableTimeline.Over t using
          (t₅; module B₀; module C₀; module B₁; module C₁; module B₂; module C₂; module B₃; module D₃;
           module B₄; module D₄; module B₅)
        open In.Tail f sep t
        module R₂ = C₂.Axis (9 , tt) using (r; kernel; dichotomy)
        module U = Through.Axis (B₂.proj 63) (compGroupHom p₂ (h 3)) R₂.r (R₂.kernel tt)
          using (descend-one)
        abstract
          lift₅ : isSurjective (B₅.proj 63)
          lift₅ x = B₅.F.Ker-A→B⊂Im-fib→A 63 x (Small.trivial (B₅.F.A→B 63)
            (EighteenEstimate.Over.fifth t (SixteenSource.Over.source t)) x)

          middle : Zero (compGroupHom p₃ (h 3))
          middle = step 2 (B₃.proj 63) p₃ (D₃.doubled 62)
            (step 1 (B₄.proj 63) p₄ (D₄.doubled 62)
              (Through.descend (B₅.proj 63) (compGroupHom p₅ (h 1)) lift₅ late))

          all : Zero (h 3)
          all = T.rec (isPropΠ λ _ → Op.is-set G _ _) (λ { (v , nz , m) →
            Through.descend (B₀.proj 63) (h 3) (C₀.all 63 tt)
              (Through.descend (B₁.proj 63) (compGroupHom p₁ (h 3)) (C₁.all 63 tt)
                (U.descend-one middle ∣ v ∣₂
                  (DyadicPowers.natural f 3 (fst p₂ ∣ v ∣₂) ∙ period (fst p₂ ∣ v ∣₂) m)
                  (R₂.dichotomy ∣ v ∣₂ nz))) }) (NuStarAxis.Over.represent t)

    abstract
      exponent : (x : fst X) → dyadic G 3 (fst f x) ≡ Op.1g G
      exponent x = sym (DyadicPowers.natural f 3 x) ∙ T.rec (Op.is-set G _ _) (λ t → Over.all t x) exists₁₂

private module NuStarPeriod where
  -- Shuffle multiplication by 24 from ⟨σ,2σ,ν⟩ across σ.
  -- The inner bracket ⟨2σ,ν,24⟩ has an even member since σν = 0.
  -- Both indeterminacies vanish after any homomorphism killing
  -- twice the σ-multiples of stem eleven.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StableStems.Range using (module Stem)
  open import StableStems.Third using (third-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  open import DoubledCone using (module LevelAt)
  open import StablePrecomposition using (module StableRight)
  open import HopfWitnesses using (σ₄₆; σ₅₃; ν₆₀)
  open import BinaryTowerLES using (V; module Op)
  import NineSpectrumShuffle as Shuffle
  import NuStarNull
  import Toda
  import TodaCoset
  import TodaPostcomposition
  open ST using (∣_∣₂)
  open IsGroupHom

  X = V 63 (S₊∙ 46)
  Y = V 63 (S₊∙ 53)
  a = σ₅₃ ∘∙ LevelAt.two 58
  d = degree 62 24
  post = π'∘∙Hom 63 σ₄₆
  module J = Shuffle.At σ₄₆ a ν₆₀ d using (module L; module R; module With)
  open J.L public using (InBracket)

  private
    module A = GroupStr (snd Y)
    module B = GroupStr (snd (Stem.G 7 44))
    module M = Toda.Triple σ₅₃ ν₆₀ d using (value)
    module R = TodaCoset.For a ν₆₀ d
    two = LevelAt.two 51
    e = ∣ idfun∙ (S₊∙ 53) ∣₂
    abstract
      right : T.∥ J.R.Right ∥₁
      right = Iso.fun ST.PathIdTrunc₀Iso (source-degree 62 24 ν₆₀
        ∙ Chart.period 23 (Stem.G 3 55) (third-stem 55) ∣ ν₆₀ ∣₂)

      slide : T.∥ two ∘∙ σ₅₃ ≡ a ∥₁
      slide = Iso.fun ST.PathIdTrunc₀Iso (pres· (snd (StableRight.precompose 7 44 σ₅₃ (S₊∙ 53))) e e
        ∙ cong₂ B._·_ (cong ∣_∣₂ (∘∙-idʳ σ₅₃)) (cong ∣_∣₂ (∘∙-idʳ σ₅₃))
        ∙ cong ∣_∣₂ (sym (LevelAt.double 58 σ₅₃)))

      twice : (x : fst Y) → fst (π'∘∙Hom 63 two) x ≡ Op.twice Y x
      twice = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        pres· (snd (StableRight.precompose 11 40 u (S₊∙ 53))) e e
          ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u))

      even : (r : J.R.Right) → T.∥ Σ[ x ∈ fst Y ] J.R.InBracket (Op.twice Y x) ∥₁
      even r = T.map2 (λ p q → M.value q r , subst J.R.InBracket (twice (M.value q r))
        (TodaPostcomposition.Along.post two σ₅₃ a p ν₆₀ d q r))
        slide (Iso.fun ST.PathIdTrunc₀Iso NuStarNull.null)

      degree-action : {D : Pointed₀} (x : π' 64 D) →
        ST.map (_∘∙ suspMap 62 d) x ≡ pos 24 ℤ[ V 63 D ]· x
      degree-action = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 62 24)

  module In {G : Group₀} (f : GroupHom X G)
    (kill : (x : fst Y) → isInKer f (Op.twice X (fst post x))) where
    private
      module U = GroupStr (snd G)
      h = compGroupHom post f
      abstract
        twice-zero : (x : fst Y) → isInKer h (Op.twice Y x)
        twice-zero x = cong (fst f) (pres· (snd post) x x) ∙ kill x

        before : (x : fst R.L) → isInKer h (fst R.pre x)
        before x = cong (fst h) (degree-action x) ∙ homPresℤ· h x (pos 24)
          ∙ multiply G (fst h x) 12 2 ∙ cong (pos 12 ℤ[ G ]·_)
            (cong (fst h x U.·_) (U.·IdR (fst h x)) ∙ sym (pres· (snd h) x x) ∙ twice-zero x)
          ∙ rUnitℤ· G (pos 12)

        after : J.L.Left → (x : fst R.R) → isInKer h (fst R.post x)
        after p = ST.elim (λ _ → isProp→isSet (U.is-set _ _)) λ u → cong (fst f)
          (cong ∣_∣₂ (sym (∘∙-assoc σ₄₆ a u) ∙ cong (_∘∙ u) p ∙ ΣPathP (refl , sym (rUnit refl))))
          ∙ pres1 (snd f)

      module On (p : J.L.Left) where
        module Q = R.Read h before (after p) using (independent)
        read : (x : fst R.G) → J.R.InBracket x → R.B.K.Candidate
        read x m = x , subst (λ u → u) (R.B.agree x) m
        abstract
          vanishes : (q : J.R.Left) (r : J.R.Right) → isInKer h (J.R.value q r)
          vanishes q r = T.rec (U.is-set _ _) (λ { (v , m) →
            Q.independent (read _ T.∣ q , r , refl ∣₁) (read _ m) ∙ twice-zero v }) (even r)

    abstract
      period : (x : fst X) → InBracket x → pos 24 ℤ[ G ]· fst f x ≡ U.1g
      period x m = sym (homPresℤ· f x (pos 24)) ∙ cong (fst f) (sym (degree-action x))
        ∙ T.rec2 (U.is-set _ _) (λ { (p , q , v) r → cong (fst f)
          (cong (ST.map (_∘∙ suspMap 62 d)) (sym v)
            ∙ J.With.shuffle p q r (isConnectedSubtr 3 44 (sphereConnected 46)))
          ∙ presinv (snd f) (fst post (J.R.value q r)) ∙ cong U.inv (On.vanishes p q r)
          ∙ GroupTheory.inv1g G }) m right

open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import DyadicPowers using (dyadic)
open import CyclicDyadic using (module Powers)
open import HigherBinary using (module Stem18)
open import NuStarPrimary using (A; module P; four; module Q; X; Member; section)
open import NuStarStable using (G₁₈; InBracket)
open import SeparatedQuotients using (bounded)
import EighteenSigmaBound

private
  module U = GroupStr (snd A)
  module L = GroupStr (snd Stem18.L)
  module At (G : Group₀) (f : GroupHom G₁₈ G)
    (z₆ : (v : fst G) → dyadic G 6 v ≡ GroupStr.1g (snd G)) where
    module V = GroupStr (snd G)
    module B = EighteenSigmaBound.For f (bounded 6 f (λ x → z₆ (fst f x)))
    module N = NuStarPeriod.In f B.sigma using (period)
    abstract
      reduce : (x : fst G) → dyadic G 6 x ≡ V.1g → pos 24 ℤ[ G ]· x ≡ V.1g → dyadic G 3 x ≡ V.1g
      reduce x z h = sym (Powers.read G 3 x) ∙ sym (V.·IdR (pos 8 ℤ[ G ]· x))
        ∙ cong ((pos 8 ℤ[ G ]· x) V.·_) (sym (Powers.read G 6 x ∙ z))
        ∙ sym (distrℤ· G x (pos 8) (pos 64))
        ∙ cong (λ j → j ℤ[ G ]· x) (sym (pos+ 8 64))
        ∙ multiply G x 3 24 ∙ cong (pos 3 ℤ[ G ]·_) h ∙ rUnitℤ· G (pos 3)

      period : (x : fst G₁₈) → InBracket x → dyadic G 3 (fst f x) ≡ V.1g
      period x m = reduce (fst f x) (z₆ (fst f x)) (N.period x m)

Exact : fst A → Type
Exact x = (dyadic A 3 x ≡ U.1g) × (¬ (dyadic A 2 x ≡ U.1g))

abstract
  eight : (x : fst G₁₈) → InBracket x → dyadic A 3 (fst P.binary x) ≡ U.1g
  eight = At.period A P.binary Stem18.exponent

  exponent : (x : fst A) → dyadic A 3 x ≡ U.1g
  exponent x = sym (cong (dyadic A 3) (cong fst (retEq (fst P.chart) (x , L.1g))))
    ∙ EighteenExponent.For.exponent P.binary
      (bounded 6 P.binary (λ v → Stem18.exponent (fst P.binary v))) eight (fst P.put x)

  sphere : T.∥ Σ[ x ∈ fst G₁₈ ] InBracket x × Exact (fst P.binary x) ∥₁
  sphere = T.map (λ { (v , m , nz) → v , m , eight v m , nz }) four

  spectrum : T.∥ Σ[ x ∈ fst X ] Member x × Exact (fst Q.binary x) ∥₁
  spectrum = T.map (λ { (v , m , nz) → v , m ,
    sym (cong (dyadic A 3) (NuStarPrimary.compatible v))
      ∙ eight (fst (fst NuStarPrimary.up) v) m , nz }) section
