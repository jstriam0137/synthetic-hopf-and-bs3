{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSixIntegral where

-- Assemble π₂₁(S⁶). The two ternary factors consist of a Hopf
-- generator and a suspension, while the fifth factor is suspended.

private module FifteenSixBinary where
  -- The old E₅-kernel mark on π₁₉(S⁵) forces H₆ into a single
  -- binary line. A class of order four then decides the extension.

  open import Cubical.Relation.Nullary using (¬_)

  private module BinaryLineExtension where
    -- A four-torsion group with a Klein kernel, boundary into an
    -- involution and one class of order four.

    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import ThreeByThree using (send; Period)

    private module KleinByTwo where
      -- An order-four element determines a nonsplit extension of C₂
      -- by a Klein group. Pick a complementary involution in the kernel.
      open import Cubical.Foundations.Isomorphism using (invIso)
      open import Cubical.Data.Fin.Base using (fzero; fone; fzero≠fone)
      open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
      open import Cubical.Data.Sigma using (_×_)
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
      open import StemSeven.TorsionTransfer using (Comm)
      open import StemThree.FiniteFamilyBound
      open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
      open import StemThree.GroupImageBound using (extension; kernel-read)
      open import SplitKernel using (Klein; e₁; e₂)
      open import CyclicDyadic using (module Powers)
      open import CyclicDyadicPair using (module Pair)
      import JamesDifferential
      open IsGroupHom

      module Chart = Pair 1 0 2 0 refl refl using (module With; C)

      small : Bound 4 (fst Klein)
      small = isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)

      private
        module K = GroupStr (snd Klein)
        Complement : fst Klein → Type₀
        Complement i = Σ[ v ∈ fst Klein ] Period 2 Klein v × (¬ (v ≡ K.1g)) × (¬ (i ≡ v))

        separate : (i : fst Klein) → Complement i
        separate (i , j) = ℤ/2-elim {A = λ k → Complement (k , j)}
          (e₁ , refl , (λ e → fzero≠fone {k = 0} (sym (cong fst e))) , λ e → fzero≠fone {k = 0} (cong fst e))
          (e₂ , refl , (λ e → fzero≠fone {k = 0} (sym (cong snd e))) , λ e → fzero≠fone {k = 0} (sym (cong fst e))) i

      module At {G Y : Group₀} (c : Comm G) (f : GroupHom G Y)
        (u : GroupHom Klein G) (mono : isInjective u)
        (cover : (x : fst G) → isInKer f x → isInIm u x)
        (few : ImageBound 2 (fst f)) where
        private module A = GroupStr (snd G)
        bound : Bound 8 (fst G)
        bound = extension idGroupHom f {m = 2} {n = 4} few
          (image-via (kernel-read idGroupHom f) (fst u) (λ { (x , p) → cover x p }) (source-bound (fst u) small))

        module With (s : fst G) (p : Period 4 G s) (live : ¬ Period 2 G s) where
          Marked = Σ[ e ∈ GroupEquiv Chart.C G ] fst (fst e) (fone , fzero) ≡ s
          private
            give : (i : fst Klein) → fst u i ≡ pos 2 ℤ[ G ]· s → Marked
            give i q = Result.chart bound , Result.first
              where
              v = fst (separate i)
              r = snd (separate i)
              module Result = Chart.With G c s (fst u v)
                (sym (Powers.read G 2 s) ∙ p ,
                sym (Powers.read G 1 (fst u v)) ∙ send {n = 2} u v (fst r) ,
                (λ a → live (Powers.read G 1 s ∙ a)) ,
                (λ a → fst (snd r) (mono v a)) ,
                λ a → snd (snd r) (isInjective→isMono u mono {i} {v} (q ∙ Powers.read G 1 s ∙ a)))

          marked : Period 2 Y (fst f s) → Marked
          marked h = let i , q = JamesDifferential.Mono.liftOnce u mono _ (cover _ (homPresℤ· f s (pos 2) ∙ h))
            in give i q

    private module TwelveBoundary where
      -- A boundary onto a specified involution leaves room for at most
      -- two values of a four-torsion group in C₂ × C₂ × C₃.
      open import Cubical.Foundations.Isomorphism using (invIso)
      open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
      open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
      import Cubical.Data.Sum.Base as Sum
      import Cubical.Data.Empty as Empty
      import Cubical.HITs.PropositionalTruncation as T
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
      open import StemSeven.TorsionTransfer using (inverse)
      open import StemThree.FiniteFamilyBound
      open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound; image-two-candidates)
      open import TwelveCoordinates as Coords using (Klein; Y₀)
      import BoundaryLine
      open IsGroupHom

      module At {G Y Z : Group₀} (f : GroupHom G Y)
        (torsion : (x : fst G) → Period 4 Y (fst f x))
        (e : GroupEquiv Y₀ Y) (d : GroupHom Y Z)
        (zero : (x : fst G) → isInKer d (fst f x))
        (m : fst Z) (p : Period 2 Z m) (live : ¬ (m ≡ GroupStr.1g (snd Z)))
        (hit : isInIm d m) where
        module A = Coords.At e
        private
          module K = GroupStr (snd Klein)
          module V = GroupStr (snd Y)
          module W = GroupStr (snd Z)
          g = compGroupHom A.i d
          small : Bound 4 (fst Klein)
          small = isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)

          point : Fin 2 → fst Z
          point (0 , _) = W.1g
          point (1 , _) = m
          point (2 , ())
          unique : (i j : Fin 2) → point i ≡ point j → i ≡ j
          unique (0 , _) (0 , _) q = refl
          unique (0 , _) (1 , _) q = Empty.rec (live (sym q))
          unique (1 , _) (0 , _) q = Empty.rec (live q)
          unique (1 , _) (1 , _) q = refl
          unique (2 , ()) _ q
          unique _ (2 , ()) q

          reaches : (i : Fin 2) → isInIm g (point i)
          reaches = ℤ/2-elim {A = λ i → isInIm g (point i)} T.∣ K.1g , pres1 (snd g) ∣₁
            (T.map (λ { (v , t) → fst (A.triple v) , cong (fst d) (snd (A.triple v))
              ∙ homPresℤ· d v (pos 3) ∙ cong (pos 3 ℤ[ Z ]·_) t
              ∙ sym (W.·IdR _) ∙ snd (inverse 2 3 1 1 refl) Z m p }) hit)

          k : fst G → fst Klein
          k x = fst (A.two-axis (fst f x) (torsion x))

          read : (x : fst G) → fst A.i (k x) ≡ fst f x
          read x = snd (A.two-axis (fst f x) (torsion x))

          killed : (x : fst G) → isInKer g (k x)
          killed x = cong (fst d) (read x) ∙ zero x

        abstract
          bit : (x : fst G) → Period 2 Y (fst f x)
          bit x = cong (pos 2 ℤ[ Y ]·_) (sym (read x)) ∙ A.line (k x)

          small-image : (x : fst G) → ¬ isInKer f x → ImageBound 2 (fst f)
          small-image x n = image-two-candidates (fst f) V.1g (fst f x)
            (λ v → T.map (Sum.map (λ r → sym (read v) ∙ cong (fst A.i) r ∙ pres1 (snd A.i))
              (λ r → sym (read v) ∙ cong (fst A.i) r ∙ read x))
              (BoundaryLine.At.cases {n = 2} g small point (λ {i} {j} → unique i j)
                reaches (k x) (killed x)
                (isInjective→isMono A.i A.mono-two {k x K.· k x} {K.1g}
                  (pres· (snd A.i) _ _ ∙ cong (fst A.i (k x) V.·_) (sym (V.·IdR _))
                    ∙ A.line (k x) ∙ sym (pres1 (snd A.i))))
                (λ t → n (sym (read x) ∙ cong (fst A.i) t ∙ pres1 (snd A.i))) (k v) (killed v)))

    open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import StemSeven.TorsionTransfer using (Comm; module Torsion)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import TwelveCoordinates using (Klein; Y₀)

    open IsGroupHom

    module At {A G Y Z : Group₀} (a : Comm A) (c : Comm G)
      (u : GroupHom A G) (f : GroupHom G Y)
      (monic : isInjective u)
      (cover : (x : fst G) → isInKer f x → isInIm u x)
      (low : (x : fst A) → Period 4 A x → Period 2 A x)
      (binary : GroupEquiv Klein (Torsion.group A a 2))
      (e : GroupEquiv Y₀ Y) (d : GroupHom Y Z)
      (zero : (x : fst G) → isInKer d (fst f x))
      (m : fst Z) (p : Period 2 Z m) (live : ¬ (m ≡ GroupStr.1g (snd Z)))
      (hit : isInIm d m) where
      module X = Torsion A a 2 using (group; scale)
      module B = Torsion G c 4 using (group; scale)
      module V = GroupStr (snd B.group)
      private
        i : GroupHom B.group G
        i = fst , makeIsGroupHom λ _ _ → refl
        h = compGroupHom i f
        j : GroupHom X.group B.group
        fst j (x , q) = fst u x , send {n = 4} u x (multiply A x 2 2
          ∙ cong (pos 2 ℤ[ A ]·_) q ∙ rUnitℤ· A (pos 2))
        snd j = makeIsGroupHom λ x y → kerGroup≡ B.scale (pres· (snd u) (fst x) (fst y))
        k = compGroupHom (GroupEquiv→GroupHom binary) j
        module L = TwelveBoundary.At h (λ x → send {n = 4} f (fst x) (snd x))
          e d (λ x → zero (fst x)) m p live hit using (bit; small-image)
        mono : isInjective k
        mono x r = sym (retEq (fst binary) x) ∙ cong (invEq (fst binary))
          (kerGroup≡ X.scale (monic (fst (fst (fst binary) x)) (cong fst r)) ∙ sym (pres1 (snd binary)))
          ∙ retEq (fst binary) _
        small : (x : fst G) → Period 4 G x → (w : fst A) → fst u w ≡ x → Period 2 A w
        small x q w t = low w (monic _ (homPresℤ· u w (pos 4) ∙ cong (pos 4 ℤ[ G ]·_) t ∙ q))
        exact : (x : fst B.group) → isInKer h x → isInIm k x
        exact (x , q) r = T.map (λ { (w , t) → let b = w , small x q w t in
          invEq (fst binary) b , cong (fst j) (secEq (fst binary) b) ∙ kerGroup≡ B.scale t }) (cover x r)
        comm : Comm B.group
        comm x y = kerGroup≡ B.scale (c (fst x) (fst y))

      module From (s : fst G) (q : Period 4 G s) (n : ¬ Period 2 G s) where
        private
          x : fst B.group
          x = s , q
          nonzero : ¬ isInKer h x
          nonzero r = n (T.rec (GroupStr.is-set (snd G) _ _) (λ { (w , t) →
            cong (pos 2 ℤ[ G ]·_) (sym t) ∙ send {n = 2} u w (small s q w t) }) (cover s r))
          module K = KleinByTwo.At comm h k mono exact (L.small-image x nonzero)
            using (module With; bound)
          module C = K.With x (kerGroup≡ B.scale q) (λ t → n (cong fst t)) using (Marked; marked)

        marked : C.Marked
        marked = C.marked (L.bit x)

        bound = K.bound

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  import Cubical.Algebra.Group.Base
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import StemSeven.TorsionTransfer using (module Torsion)
  import StemThree.TwoPrimaryReadout
  open import ChosenCharts using (C; _⊕_)
  open import ThreeByThree using (Period)
  open import TenthUnstable using (twenty-one-eleven)
  open import SixRestriction using (encode; u; one; letter)
  open import GroupEquivalenceDescent using (equiv-set)
  open import Cubical.Foundations.HLevels using (isSetΣSndProp)
  open import Cubical.Data.Fin.Base using (fone; fzero)
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import SplitKernel using (Klein)
  open import FifteenFifthMarked using (binary)
  open import FifteenBinaryAxes using (Odd)
  import SelectedJamesPairs
  open import FifteenSixExact using (A₅; A₆; Y; E₅; H; module On)
  open import FifteenFifthMono using (injective)
  open import FifteenSixOdd using (b; c)
  open import FifteenSixLift using (A₇; module Four; module FromSeven)
  import FifteenFifthBinary as F
  import FourteenFifthKernelMark as K
  import FourteenOddDouble as M
  module B = BinaryLineExtension using (module At)
  import SixJames

  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    private
      module J = On h p using (boundary; exact; following; previous)
      abstract
        point : Σ[ m ∈ fst M.A₅ ] (Period 2 M.A₅ m) ×
          ((¬ (m ≡ Cubical.Algebra.Group.Base.GroupStr.1g (snd M.A₅))) ×
            Cubical.Algebra.Group.Morphisms.isInIm J.boundary m)
        point = fst K.mark , snd K.mark , (λ t → K.nonzero (kerGroup≡ K.Bit.scale t))
          , J.previous (fst K.mark) K.killed
        small : (x : fst A₅) → Period 4 A₅ x → Period 2 A₅ x
        small x t = F.reduced x (sym (StemThree.TwoPrimaryReadout.multiply A₅ x 2 2) ∙ t)

    module From (x : fst Four.group) (n : ¬ Period 2 A₆ (fst x)) =
      B.At.From {A₅} {A₆} {Y} {M.A₅} b c E₅ (H h) injective J.exact
        small binary twenty-one-eleven J.boundary J.following (fst point) (fst (snd point))
        (fst (snd (snd point))) (snd (snd (snd point))) (fst x) (snd x) n

  private
    module James = SelectedJamesPairs.At.With 3 encode one u letter using (module Value)
    abstract
      few : (x : fst Four.group) → ¬ Period 2 A₆ (fst x) → Bound 8 (fst Four.group)
      few x n = T.rec (isPropBound 8 (fst Four.group))
        (λ { (h , p) → At.From.bound h p x n }) SixJames.extension

  module Given (exp : (x : fst A₆) → Period 60 A₆ x)
    (e : GroupEquiv (Klein ⊕ ((C 8 ⊕ C 2) ⊕ Odd)) A₇) where
    open FromSeven exp e few public using (generator; suspends; large) renaming (injective to monic)
    private
      module G = Cubical.Algebra.Group.Base.GroupStr (snd Four.group) using (is-set)
      Marked = Σ[ i ∈ GroupEquiv (C 4 ⊕ C 2) Four.group ] fst (fst i) (fone , fzero) ≡ generator
      module Chosen = James.Value {Z = Marked} (isSetΣSndProp equiv-set (λ _ → G.is-set _ _))
        (λ h p → At.From.marked h p generator large) using (value)

    chart : GroupEquiv (C 4 ⊕ C 2) Four.group
    chart = fst Chosen.value

    first : fst (fst chart) (fone , fzero) ≡ generator
    first = snd Chosen.value

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; idGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.CoprimeSplit as CRT
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (Period)
open import MultipleLift using (Divides)
open import OddGraph15 using (E²)
open import FifteenSixExact using (A₅; A₆)
open import FifteenSixOdd using (c; b; basis; upper; module Odd)

open import FifteenSixLift using (A₇)
open import FifteenBinaryAxes using () renaming (Odd to OddFactors)
open import SplitKernel using (Klein)
open import FifteenFifthMarked using (fifth)
open import FiveDouble using (division)
import FifteenCubicMark as Third
import FifteenFifthExponent as F

P = (C 4 ⊕ C 2) ⊕ C 3 ⊕ C 3 ⊕ C 5

private
  module A = CRT.On.Split A₅ b 3 5 (inverse 3 5 2 3 refl) using (equivalence)
  module B = CRT.On A₆ c using (module Split; full)
  module S = B.Split 4 15 (inverse 4 15 3 11 refl) using (equivalence)

module With (d : Divides 5 (E² 0)) where
  abstract
    exponent : (x : fst A₆) → Period 60 A₆ x
    exponent = upper (F.At.exponent d)

private
  module G = GroupStr (snd A₆)
  OddModel = C 3 ⊕ C 3 ⊕ C 5

  odd : GroupEquiv OddModel Odd.group
  odd = compGroupEquiv (CRT.product idGroupEquiv
    (compGroupEquiv (CRT.product Third.five fifth) A.equivalence)) basis

  exponent = With.exponent division

module Given (e : GroupEquiv (Klein ⊕ ((C 8 ⊕ C 2) ⊕ OddFactors)) A₇) where
  module X = FifteenSixBinary.Given exponent e

  chart : GroupEquiv P A₆
  chart = compGroupEquiv (CRT.product X.chart odd)
    (compGroupEquiv S.equivalence (B.full 60 exponent))

  first : fst (fst chart) ((fone , fzero) , GroupStr.1g (snd OddModel)) ≡ fst X.generator
  first = cong₂ G._·_ (cong fst X.first) (cong fst (IsGroupHom.pres1 (snd odd))) ∙ G.·IdR _
