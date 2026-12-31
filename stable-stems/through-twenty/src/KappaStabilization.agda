{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaStabilization where

-- The marked κ₇ and the other value of its Moore bracket both
-- stabilize to the marked fourfold class κ. The two negatives give
-- the opposite orientation. The entire image of S⁷ is {0, κ}.

open import Cubical.Foundations.Prelude hiding (lift; lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop; ≡-×)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Relation.Nullary using (¬_; yes; no; EquivPresDiscrete)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import StemSeven.TorsionTransfer using (Inverse; inverse; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import LowProducts using (ν; η²)
open import SuspensionComposition using (module Post)
open import SuspendedClasses using (up∙; compose)
open import StableStems.Vanishing using (fifth-stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import ElevenHighKernel using (A₁₀; E₉)
open import ZetaDescent using (onto-nine)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import PeriodCharts using (period)
open import FourteenthSixDescent using (A₆; E₆)
open import FourteenthDescent using (Stable; rise)
open import FourteenthOctonion using (A₇; from-seven)
open import FourteenthUpper using (descend-six)
open import FourteenStable using (κ; chart; kappa; square; bracket; exponent; vanishes)
open import FourteenHopfChoice using (stable-bit; module Cup)
open import FourteenNuTorsion using (by-ν₇; twice; even)
open import SevenRestriction using (encode; u; letter; one)
open import KappaSeven using (κ₇; Represents)
import KappaMoore
open KappaMoore.Cell using (M; d; q; α; αj)
open KappaMoore.Correction using (top) renaming (read to correct)
import NuEightAction
import SixthBinaryInjection as Injection
import SixthZetaDetector as Detector
import SixthZetaHalves
import SixthSquareTransfer
import FourteenSixComplete
import FourteenthSixAxis as Six
import FourteenthHopfAxis as Seven
import CyclicInvolutionImage
import CyclicOrder504
import SuspendedExtensionFactor as Extension
import TodaIndeterminacy
import KappaSeparation as F
import FourteenHopfChoice as Hopf
import FourteenFromNine
import FourteenthJamesImage as Image
import FourteenBinary as Fourteenth
import SevenBinaryHopf
import SevenMooreHopf as Moore

open IsGroupHom

-- Transfer an order test across a commuting square. The vertical
-- maps are suspensions here. An odd kernel on the right cannot
-- erase a nonzero binary residue detected below.
module Transfer where
  module Square {X Y U V : Group₀} (E : GroupHom X Y) (F : GroupHom U V)
    (p : GroupHom X U) (q : GroupHom Y V)
    (commutes : (x : fst X) → fst F (fst p x) ≡ fst q (fst E x))
    (n k : ℕ) (odd : Inverse 2 k)
    (order : (x : fst X) → Period (2 · n) X x)
    (detect : (x : fst X) → isInKer p x → Period n X x)
    (ker : (u : fst U) → isInKer F u → Period k U u) where

    abstract
      below : (x : fst X) → isInKer q (fst E x) → Period n X x
      below x t = sym (snd odd X (pos n ℤ[ X ]· x) (sym (multiply X x 2 n) ∙ order x))
        ∙ cong (pos (fst odd) ℤ[ X ]·_) (sym (multiply X x k n)
          ∙ cong (λ j → pos j ℤ[ X ]· x) (·-comm k n) ∙ multiply X x n k
          ∙ detect (pos k ℤ[ X ]· x) (homPresℤ· p x (pos k) ∙ ker (fst p x) (commutes x ∙ t)))
        ∙ rUnitℤ· X (pos (fst odd))

      above : isSurjective E → (y : fst Y) → isInKer q y → Period n Y y
      above onto y t = T.rec (GroupStr.is-set (snd Y) _ _) (λ { (x , e) →
        subst (Period n Y) e (ThreeByThree.send {n = n} E x (below x (cong (fst q) e ∙ t))) }) (onto y)

  -- An exponent-two image of a cyclic group is generated by the
  -- class of one. No decidable equality on the target is needed.
  module Binary {A B : Group₀} (k : ℕ) (e : GroupEquiv (ℤGroup/ suc k) A)
    (f : GroupHom A B) (two : (x : fst A) → Period 2 B (fst f x)) where
    module C = Chart k A e
    y = fst f C.generator
    private module V = GroupStr (snd B)
    private
      module I = CyclicInvolutionImage.Along k T.∣ e ∣₁ f
        (λ x → cong (fst f x V.·_) (sym (V.·IdR _)) ∙ two x) using (generator)

    abstract
      identify : (x : fst A) → ¬ isInKer f x → fst f x ≡ y
      identify = I.generator e

      action : (n : ℕ) → ((x : fst A) → Period n A x → isInKer f x) →
        ((x : fst A) → isInKer f x → Period n A x) →
        (x : fst A) → isInKer f x ⊎ (fst f x ≡ y)
      action n even test x with EquivPresDiscrete (fst e) discreteFin
        (pos n ℤ[ A ]· x) (GroupStr.1g (snd A))
      ... | yes p = inl (even x p)
      ... | no p = inr (identify x (λ t → p (test x t)))

-- The sixth powers in any image of C₂ ⊕ C₄ ⊕ C₃ constitute
-- at most a line. Nonzero values calculated in different ways agree.
module SixthPowerLine where
  P = (C 2 ⊕ C 4) ⊕ C 3

  private
    module P = GroupStr (snd P)
    z : fst P
    z = ((0 , tt) , (2 , tt)) , (0 , tt)
    abstract
      cases : (x : fst P) → (pos 6 ℤ[ P ]· x ≡ P.1g) ⊎ (pos 6 ℤ[ P ]· x ≡ z)
      cases ((i , (0 , _)) , k) = inl (≡-× (≡-× (period 1 3 i) refl) (period 2 2 k))
      cases ((i , (1 , _)) , k) = inr (≡-× (≡-× (period 1 3 i) refl) (period 2 2 k))
      cases ((i , (2 , _)) , k) = inl (≡-× (≡-× (period 1 3 i) refl) (period 2 2 k))
      cases ((i , (3 , _)) , k) = inr (≡-× (≡-× (period 1 3 i) refl) (period 2 2 k))
      cases ((i , (4 , ())) , k)

  module Along {A B : Group₀} (f : GroupHom A B) where
    read : fst A → fst B
    read x = fst f (pos 6 ℤ[ A ]· x)
    private
      module B = GroupStr (snd B)
      module At (e : GroupEquiv P A) where
        value = fst f (fst (fst e) z)
        abstract
          unique : (x : fst A) → ¬ (read x ≡ B.1g) → read x ≡ value
          unique x n = Sum.rec (λ p → Empty.rec (n (cong (fst f) (sym t ∙ cong (fst (fst e)) p
            ∙ pres1 (snd e)) ∙ pres1 (snd f))))
            (λ p → cong (fst f) (sym t ∙ cong (fst (fst e)) p)) (cases (invEq (fst e) x))
            where
            t : fst (fst e) (pos 6 ℤ[ P ]· invEq (fst e) x) ≡ pos 6 ℤ[ A ]· x
            t = homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 6)
              ∙ cong (pos 6 ℤ[ A ]·_) (secEq (fst e) x)

    abstract
      same : T.∥ GroupEquiv P A ∥₁ → (x y : fst A) → ¬ (read x ≡ B.1g) →
        ¬ (read y ≡ B.1g) → read x ≡ read y
      same shape x y m n = T.rec (B.is-set _ _) (λ e → At.unique e x m ∙ sym (At.unique e y n)) shape

-- With β fixed as a homotopy class, the full unstable Toda bracket
-- has precisely two values. Its translation is ν₇ applied to any
-- generator of π₂₁(S¹⁰), independently of the generator chosen.
module Indeterminacy where
  private
    module A = GroupStr (snd A₇)
    e = All.twenty-one-ten complete
    module Parity = Transfer.Binary 503 e by-ν₇ twice using (module C; action; identify)

  -- The ν-composite detects exactly the odd multiples. If its
  -- desuspension is killed by E₆, it is killed by three. Cancel
  -- this odd factor on the involution 252x.
    module Detect = Transfer.Square E₉ E₆ Detector.post by-ν₇
      (Post.natural 19 8 5 (ν 1) 1) 252 3 (inverse 2 3 1 1 refl)
      (PeriodCharts.along 504 (All.twenty-nine complete)
        (PeriodCharts.both 504 (PeriodCharts.period 1 252) (PeriodCharts.period 503 1)))
      Detector.detects Injection.kernel using (above; below)

  abstract
    detects : (x : fst A₁₀) → isInKer by-ν₇ x → Period 252 A₁₀ x
    detects = Detect.above onto-nine

  ζ₁₀ = Parity.C.generator
  νζ = fst by-ν₇ ζ₁₀
  other = κ₇ A.· νζ

  abstract
    nonzero : ¬ (νζ ≡ 1π' 21)
    nonzero t = CyclicOrder504.At.full e (detects ζ₁₀ t)

    odd : (x : fst A₁₀) → ¬ Period 252 A₁₀ x → fst by-ν₇ x ≡ νζ
    odd x p = Parity.identify x (λ t → p (detects x t))

    action : (x : fst A₁₀) → isInKer by-ν₇ x ⊎ (fst by-ν₇ x ≡ νζ)
    action = Parity.action 252 even detects

    half : T.∥ Σ[ x ∈ fst A₆ ] νζ ≡ pos 2 ℤ[ A₇ ]· fst E₆ x ∥₁
    half = T.rec T.squash₁ (λ { (z , m , n) → T.map
      (λ { (x , p) → x , sym (Post.natural 19 8 5 (ν 1) 1 z
        ∙ Parity.identify (fst E₉ z) (λ t → n (Detect.below z t))) ∙ p })
      (SixthZetaHalves.With.halves (η² 6 ∘∙ σ 3) z m) }) FourteenSixComplete.primitive-value

    -- The variation is also twelve times σ′σ₁₄. This pins down
    -- its location in the marked chart without choosing a sign.
    axis : νζ ≡ pos 12 ℤ[ A₇ ]· Seven.axis
    axis = T.rec (ST.squash₂ _ _) (λ { (x , p) → compare x p }) half
      where
      module L = SixthPowerLine.Along E₆

      three : pos 3 ℤ[ A₇ ]· νζ ≡ νζ
      three = cong (νζ A.·_) (twice ζ₁₀) ∙ A.·IdR _

      compare : (x : fst A₆) → νζ ≡ pos 2 ℤ[ A₇ ]· fst E₆ x → νζ ≡ pos 12 ℤ[ A₇ ]· Seven.axis
      compare x p = r ∙ L.same FourteenSixComplete.twenty-six x Six.axis
        (λ h → nonzero (r ∙ h))
        (λ h → FourteenSixComplete.seven (sym SixthSquareTransfer.transfer ∙ h))
        ∙ SixthSquareTransfer.transfer
        where
        r : νζ ≡ L.read x
        r = sym three ∙ cong (pos 3 ℤ[ A₇ ]·_) p ∙ sym (multiply A₇ (fst E₆ x) 3 2)
          ∙ sym (homPresℤ· E₆ x (pos 6))

    distinct : ¬ (κ₇ ≡ other)
    distinct t = nonzero (GroupTheory.·CancelL A₇ κ₇ (sym t ∙ sym (A.·IdR κ₇)))

  Cases : fst A₇ → Type₀
  Cases x = (κ₇ ≡ x) ⊎ (other ≡ x)

  private
    cases-prop : (x : fst A₇) → isProp (Cases x)
    cases-prop x = isProp⊎ (ST.squash₂ _ _) (ST.squash₂ _ _) (λ p q → distinct (p ∙ sym q))

    module At (β : S₊∙ 19 →∙ M) where
      module I = TodaIndeterminacy.For (ν 2) (up∙ 1 α) (up∙ 1 β)
        using (module K; Left; Right; closed; contains; shift)

      abstract
        left : (u : I.Left) → ∣ u ∘∙ up∙ 2 β ∣₂ ≡ 1π' 21
        left u = T.rec (ST.squash₂ _ _) (λ { (v , t) →
          cong (ST.map (_∘∙ up∙ 2 β)) (sym t)
          ∙ cong ∣_∣₂ (∘∙-assoc v (up∙ 2 q) (up∙ 2 β) ∙ cong (v ∘∙_) (sym (compose 2 q β)))
          ∙ NuEightAction.Seven.vanishes v ∣ up∙ 2 (q ∘∙ β) ∣₂ })
          (Extension.At.factor d 1 u (isContr→isProp (fifth-stem 0) _ _))

        shift : (x : I.K.Classes) (u : I.Left) (v : I.Right) →
          I.shift x u v ≡ x A.· fst by-ν₇ ∣ v ∣₂
        shift = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → funExt λ _ → ST.squash₂ _ _ _ _))
          (λ x u v → cong (A._· (∣ x ∣₂ A.· fst by-ν₇ ∣ v ∣₂)) (left u) ∙ A.·IdL _)

        covers : I.K.Member κ₇ → (x : fst A₇) → I.K.Member x → Cases x
        covers m x t = T.rec (cases-prop x) (λ { (u , v , r) → let h = sym (shift κ₇ u v) ∙ r in
          Sum.rec (λ z → inl (sym (A.·IdR _) ∙ cong (κ₇ A.·_) (sym z) ∙ h))
            (λ z → inr (cong (κ₇ A.·_) (sym z) ∙ h)) (action ∣ v ∣₂) }) (I.contains m t)

        translate : I.K.Member κ₇ → (x : fst A₁₀) → I.K.Member (κ₇ A.· fst by-ν₇ x)
        translate m = ST.elim (λ _ → isProp→isSet T.squash₁) λ v →
          subst I.K.Member (shift κ₇ (const∙ _ _) v) (I.closed m (const∙ _ _) v)

    Member = Represents KappaSeven.Lifted.β

    abstract
      other-in : Member other
      other-in = T.map (λ { (β , p , m) → β , p , At.translate β m ζ₁₀ }) KappaSeven.bracket

      covers : (x : fst A₇) → Member x → Cases x
      covers x = T.rec (cases-prop x) λ { (β , p , t) →
        T.rec (cases-prop x) (λ { (γ , r , m) →
          T.rec (cases-prop x) (λ e → At.covers β (subst (λ z → KappaSeven.Test.B.Member z κ₇) e m) x t)
            (Iso.fun ST.PathIdTrunc₀Iso (r ∙ sym p)) }) KappaSeven.bracket }

  abstract
    exact : (x : fst A₇) → Represents KappaSeven.Lifted.β x ≡ Cases x
    exact x = hPropExt T.squash₁ (cases-prop x) (covers x)
      (Sum.rec (λ p → subst Member p KappaSeven.bracket) (λ p → subst Member p other-in))

    same-double : (x : fst A₇) → Represents KappaSeven.Lifted.β x →
      pos 2 ℤ[ A₇ ]· x ≡ pos 2 ℤ[ A₇ ]· κ₇
    same-double x t = Sum.rec (λ p → cong (pos 2 ℤ[ A₇ ]·_) (sym p))
      (λ p → cong (pos 2 ℤ[ A₇ ]·_) (sym p) ∙ double) (covers x t)
      where
      double : pos 2 ℤ[ A₇ ]· other ≡ pos 2 ℤ[ A₇ ]· κ₇
      double = pres· (snd (Torsion.scale A₇ (π'-comm 19 {A = S₊∙ 7}) 2)) κ₇ νζ
        ∙ cong ((pos 2 ℤ[ A₇ ]· κ₇) A.·_) (twice ζ₁₀) ∙ A.·IdR _

  Values = Σ[ x ∈ fst A₇ ] Represents KappaSeven.Lifted.β x

  private
    pick : Fin 2 → Values
    pick = ℤ/2-elim {A = λ _ → Values} (κ₇ , KappaSeven.bracket) (other , other-in)

    label : (x : fst A₇) → Cases x → Fin 2
    label x (inl _) = fzero
    label x (inr _) = fone

    tag : Values → Fin 2
    tag (x , m) = label x (covers x m)

    section : (x : fst A₇) → (c : Cases x) → fst (pick (label x c)) ≡ x
    section x (inl p) = p
    section x (inr p) = p

    retract : (i : Fin 2) → tag (pick i) ≡ i
    retract = ℤ/2-elim {A = λ i → tag (pick i) ≡ i}
      (cong (label κ₇) (cases-prop κ₇ (covers κ₇ KappaSeven.bracket) (inl refl)))
      (cong (label other) (cases-prop other (covers other other-in) (inr refl)))

  two-values : Fin 2 ≃ Values
  two-values = isoToEquiv (iso pick tag
    (λ { (x , m) → Σ≡Prop (λ _ → T.squash₁) (section x (covers x m)) }) retract)

-- Compare the two cofiber factorizations to exclude σ².
private
  module A = GroupStr (snd Stable)
  module B = GroupStr (snd (ℤGroup/ 2))
  module D = GroupStr (snd A₇)
  coord = invEq (fst chart)
  send = fst (fst chart)
  bit = fst stable-bit

  abstract
    excludes : (i j : Fin 2) → F.Tested (send (i , j)) → i ≡ fzero
    excludes (0 , _) _ t = refl
    excludes (1 , _) (0 , _) t = Empty.rec (F.square (subst F.Tested square t))
    excludes (1 , _) (1 , _) t = Empty.rec (F.square
      (subst F.Tested (sym (pres· (snd chart) (fone , fone) (fzero , fone)) ∙ square)
        (F.addition _ _ t (F.kappa _ bracket))))
    excludes (1 , _) (2 , ())
    excludes (2 , ())

    filtered : F.Tested (fst from-seven κ₇)
    filtered = T.rec T.squash₁ (λ { (β , _ , m) → F.Filtration.Moore.At.filtered α (ν 2) β κ₇ m })
      KappaSeven.bracket

    live : bit κ₇ ≡ fone
    live = ℤ/2-elim {A = λ j → bit κ₇ ≡ j → bit κ₇ ≡ fone}
      (λ p → Empty.rec (snd (Hopf.choice κ₇ KappaSeven.z KappaSeven.At.reads KappaSeven.Lifted.outside) p))
      (λ p → p) (bit κ₇) refl

    triple : (x : fst Stable) → pos 3 ℤ[ Stable ]· x ≡ x
    triple x = cong (x A.·_) (exponent x) ∙ A.·IdR x

    kernel : (x : fst A₇) → isInKer stable-bit x → isInKer from-seven x
    kernel x z = T.rec (A.is-set _ _) (λ { (h , p) →
      T.rec (A.is-set _ _) (λ { (y , s) →
        T.rec (A.is-set _ _) (λ { (w , q) → sym (q ∙ s ∙ triple (fst from-seven x))
          ∙ vanishes w }) (descend-six y) })
        (Image.At.descend h p x (sym (Hopf.At.character h p x) ∙ z)) })
      (Cup.extension encode one u letter)

    same : (x y : fst A₇) → bit x ≡ bit y → fst from-seven x ≡ fst from-seven y
    same x y p = GroupTheory.·CancelR Stable (A.inv (fst from-seven y))
      (cong (fst from-seven x A.·_) (sym (presinv (snd from-seven) y))
        ∙ sym (pres· (snd from-seven) x (D.inv y))
        ∙ kernel (x D.· D.inv y) (pres· (snd stable-bit) x (D.inv y)
          ∙ cong₂ B._·_ p (presinv (snd stable-bit) y) ∙ B.·InvR (bit y))
        ∙ sym (A.·InvR (fst from-seven y)))

abstract
  tested : (x : fst Stable) → F.Tested x → fst (invEq (fst chart) x) ≡ fzero
  tested x h = excludes (fst (coord x)) (snd (coord x))
    (subst F.Tested (sym (secEq (fst chart) x)) h)

  stabilizes : fst from-seven κ₇ ≡ κ
  stabilizes = sym (secEq (fst chart) (fst from-seven κ₇))
    ∙ cong send (≡-× (tested _ filtered) live) ∙ kappa

  on-seven : (x : fst A₇) → fst from-seven x ≡ fst (fst chart) (fzero , fst stable-bit x)
  on-seven x = ℤ/2-elim {A = λ j → bit x ≡ j → fst from-seven x ≡ send (fzero , j)}
    (λ p → kernel x p ∙ sym (pres1 (snd chart)))
    (λ p → same x κ₇ (p ∙ sym live) ∙ stabilizes ∙ sym kappa) (bit x) refl

  coordinates : (x : fst A₇) → invEq (fst chart) (fst from-seven x) ≡ (fzero , fst stable-bit x)
  coordinates x = cong coord (on-seven x) ∙ retEq (fst chart) (fzero , bit x)

  marked : (x : fst A₇) → ¬ isInKer stable-bit x → fst from-seven x ≡ κ
  marked x t = on-seven x ∙ cong (λ j → send (fzero , j)) (ℤ/2-elim
    {A = λ j → bit x ≡ j → bit x ≡ fone} (λ p → Empty.rec (t p)) (λ p → p) (bit x) refl) ∙ kappa

  image : (x : fst Stable) → isInIm from-seven x → fst (invEq (fst chart) x) ≡ fzero
  image x = T.rec (B.is-set _ _) λ { (y , e) → cong (λ z → fst (coord z)) (sym e) ∙ cong fst (coordinates y) }

  lift : (x : fst Stable) → fst (invEq (fst chart) x) ≡ fzero →
    Σ[ y ∈ fst A₇ ] fst from-seven y ≡ x
  lift x h = let y , e = choose (snd (coord x)) in
    y , e ∙ cong send (≡-× (sym h) refl) ∙ secEq (fst chart) x
    where
    choose : (j : Fin 2) → Σ[ y ∈ fst A₇ ] fst from-seven y ≡ send (fzero , j)
    choose = ℤ/2-elim {A = λ j → Σ[ y ∈ fst A₇ ] fst from-seven y ≡ send (fzero , j)}
      (1π' 21 , pres1 (snd from-seven) ∙ sym (pres1 (snd chart)))
      (κ₇ , stabilizes ∙ sym kappa)

-- Every extension, Moore lift and pair of nullhomotopies with the
-- indicated top coordinate has precisely this stabilization.
module Triple (a : M →∙ S₊∙ 9) (β : S₊∙ 19 →∙ M)
  (extends : Moore.Extension a) (null : ∣ a ∘∙ β ∣₂ ≡ 1π' 19)
  (outside : ¬ isInIm Hopf.by-η ∣ q ∘∙ β ∣₂) where
  module Test = Moore.Test a β
  abstract
    reads : (x : fst A₇) → Test.B.Member x → fst stable-bit x ≡ fone
    reads x t = ℤ/2-elim {A = λ j → bit x ≡ j → bit x ≡ fone}
      (λ p → Empty.rec (snd (Hopf.choice x ∣ q ∘∙ β ∣₂
        (λ h r → Test.At.reads h r extends null (Hopf.live _ outside) x t) outside) p))
      (λ p → p) (bit x) refl

    stable : (x : fst A₇) → Test.B.Member x → fst from-seven x ≡ κ
    stable x t = on-seven x ∙ cong (λ j → send (fzero , j)) (reads x t) ∙ kappa

abstract
  all-values : (x : fst A₇) → KappaSeven.Represents KappaSeven.Lifted.β x → fst from-seven x ≡ κ
  all-values x = T.rec (A.is-set _ _) λ { (β , t , m) →
    Triple.stable α β (cong ∣_∣₂ αj) (cong (fst correct) t ∙ KappaSeven.Lifted.null)
      (λ p → KappaSeven.Lifted.outside (subst (isInIm Hopf.by-η) (cong (fst top) t) p)) x m }

  sign : A.inv κ ≡ κ
  sign = GroupTheory.·CancelL Stable κ (A.·InvR κ
    ∙ sym (cong (κ A.·_) (sym (A.·IdR κ)) ∙ exponent κ))

  negative : (x : fst A₇) → KappaSeven.Represents KappaSeven.Lifted.β x → fst from-seven (D.inv x) ≡ κ
  negative x t = presinv (snd from-seven) x ∙ cong A.inv (all-values x t) ∙ sign

-- The two unstable values form one oriented pair. Their negatives
-- form a disjoint pair, even though stabilization forgets the sign.

private
  module Twice = Torsion A₇ (π'-comm 19 {A = S₊∙ 7}) 2 using (scale)

  abstract
    involution : (x : fst A₇) → Period 2 A₇ x → isInKer from-seven x
    involution x t = kernel x (T.rec (B.is-set _ _) (λ { (h , p) →
      Hopf.At.read h p x (1π' 19)
        (SevenBinaryHopf.At.kernel h p x t ∙ sym (pres1 (snd Hopf.top)))
        ∙ pres1 (snd Hopf.ν̄-bit) }) (Cup.extension encode one u letter))

    lower : (x : fst A₆) → isInKer from-seven (fst E₆ x)
    lower x = T.rec (A.is-set _ _) (λ { (w , p) → sym p ∙ vanishes w }) (descend-six x)

    oriented : ¬ (D.inv κ₇ ≡ Indeterminacy.other)
    oriented t = T.rec Empty.isProp⊥ (λ { (x , p) → by x p }) Indeterminacy.half
      where
      by : (x : fst A₆) → Indeterminacy.νζ ≡ pos 2 ℤ[ A₇ ]· fst E₆ x → Empty.⊥
      by x p = Fourteenth.nonzero (sym stabilizes ∙ sym (A.·IdR _)
        ∙ cong (fst from-seven κ₇ A.·_) (sym (lower x))
        ∙ sym (pres· (snd from-seven) κ₇ (fst E₆ x))
        ∙ involution (κ₇ D.· fst E₆ x)
          (pres· (snd Twice.scale) κ₇ (fst E₆ x)
            ∙ cong₂ D._·_ (cong (κ₇ D.·_) (D.·IdR _)) (sym p)
            ∙ sym (D.·Assoc _ _ _) ∙ cong (κ₇ D.·_) (sym t) ∙ D.·InvR _))

abstract
  no-negative : (x y : fst A₇) → KappaSeven.Represents KappaSeven.Lifted.β x →
    KappaSeven.Represents KappaSeven.Lifted.β y → ¬ (D.inv x ≡ y)
  no-negative x y m n t = exclude (transport (Indeterminacy.exact x) m) (transport (Indeterminacy.exact y) n)
    where
    same-value : x ≡ y → Empty.⊥
    same-value p = Fourteenth.nonzero (sym (all-values x m) ∙ involution x
      (cong (x D.·_) (D.·IdR x ∙ p ∙ sym t) ∙ D.·InvR x))
    exclude : Indeterminacy.Cases x → Indeterminacy.Cases y → Empty.⊥
    exclude (inl p) (inl q) = same-value (sym p ∙ q)
    exclude (inr p) (inr q) = same-value (sym p ∙ q)
    exclude (inl p) (inr q) = oriented (cong D.inv p ∙ t ∙ sym q)
    exclude (inr p) (inl q) = oriented (cong D.inv (q ∙ sym t) ∙ GroupTheory.invInv A₇ x ∙ sym p)

-- Even if the chart was normalized using another input class,
-- its second generator has this same marked stabilization.
module Marked (c : FourteenFromNine.Choice) where
  private module N = FourteenFromNine.From c using (module Seven; second-nine; twenty-three-nine)

  abstract
    seven : fst from-seven (fst N.Seven.second) ≡ κ
    seven = marked _ N.Seven.detected

    nine : fst rise (fst (fst N.twenty-three-nine) (fzero , fone)) ≡ κ
    nine = cong (fst rise) N.second-nine ∙ seven
