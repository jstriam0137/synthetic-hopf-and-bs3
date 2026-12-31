{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenUpperCharts where

-- A single order calculation suffices to classify the three
-- highest unstable groups and fixes both coordinates on S¹⁴ and S¹⁵.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (send; Period)
open import StemThree.FiniteFamilyBound using (Bound)
open import DoubleAxis using (C₂; Axes)

private module BinaryAxisSection where
  -- A binary coordinate with cyclic kernel. Two choices of a section
  -- differ by at most the midpoint of the cyclic axis. Their images
  -- one suspension higher therefore agree, which removes choices from
  -- all but the first chart in a tower.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.HLevels using (isSetΣSndProp; isProp×)
  open import Cubical.Data.Nat using (ℕ; suc; ·-comm) renaming (_·_ to _*_)
  open import Cubical.Data.Fin.Base using (Fin; fone)
  open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupEquiv; compGroupHom; makeIsGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.CyclicPower using (module Generated)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import CyclicTests using (module Test)
  open import CyclicStabilization using (module Cyclic)
  open import TwelfthTen using (module Division)
  open IsGroupHom

  Section : {G : Group₀} → GroupHom G C₂ → Type₀
  Section {G} p = Σ[ a ∈ fst G ] Period 2 G a × (fst p a ≡ fone)

  private
    module B = GroupStr (snd C₂)
    prop : {G : Group₀} (p : GroupHom G C₂) (a : fst G) →
      isProp (Period 2 G a × (fst p a ≡ fone))
    prop {G} p a = isProp× (GroupStr.is-set (snd G) _ _) (B.is-set _ _)

  module At {G : Group₀} (c : Comm G) (p : GroupHom G C₂) (d : ℕ)
    (s : fst G) (period : Period (suc d) G s) (zero : isInKer p s)
    (small : Bound (suc d) (Ker p)) (i : Fin (suc d))
    (cover : Test.Covers d i i) (live : ¬ (pos (fst i) ℤ[ G ]· s ≡ GroupStr.1g (snd G))) where
    private
      module A = GroupStr (snd G)
      module V = Cyclic c p d s period zero small i cover live
      module K = Chart d (kerGroup p) V.kernel
      twice = Torsion.scale G c 2
      index = invEq (fst V.kernel)

    module With (z : Section p) where
      private
        a = fst z
        module L = Generated G a 1 (fst (snd z))
        abstract
          test : (i : Fin 2) → fst p (L.map i) ≡ i
          test = ℤ/2-elim {A = λ i → fst p (L.map i) ≡ i} (pres1 (snd p))
            (cong (fst p) (A.·IdR a) ∙ snd (snd z))
        module R = V.Section L.hom idGroupEquiv test
      chart : GroupEquiv (Axes (suc d)) G
      chart = R.chart

    private
      abstract
        express : (x : Ker p) → pos (fst (index x)) ℤ[ G ]· s ≡ fst x
        express x = cong fst (secEq (fst V.kernel) x)

    module Split {Y : Group₀} (q : GroupHom G Y)
        (base : ¬ (fst q s ≡ GroupStr.1g (snd Y))) (binary : (y : fst Y) → Period 2 Y y) where
      private
        module P = Division.Parity Y (fst q s) base (binary (fst q s))
        module M = Division.Exchange twice p

        abstract
          even : (x : fst G) (a : isInKer p (fst twice x)) →
            Σ[ k ∈ ℕ ] fst (index (fst twice x , a)) ≡ k * 2
          even x a = P.halve _ (sym (homPresℤ· q s (pos (fst (index (fst twice x , a)))))
            ∙ cong (fst q) (express (fst twice x , a)) ∙ homPresℤ· q x (pos 2) ∙ binary (fst q x))

      abstract
        adjust : (x : fst G) → fst p x ≡ fone → Section p
        adjust x r = let y , t , v = z in y , t , v ∙ r
          where
          a : isInKer p (fst twice x)
          a = homPresℤ· p x (pos 2) ∙ cong (pos 2 ℤ[ C₂ ]·_) r
          k : ℕ
          k = fst (even x a)
          u : fst G
          u = pos k ℤ[ G ]· s
          h : fst twice u ≡ fst twice x
          h = sym (multiply G s 2 k) ∙ cong (λ n → pos n ℤ[ G ]· s)
            (·-comm 2 k ∙ sym (snd (even x a))) ∙ express (fst twice x , a)
          z : Σ[ u ∈ fst G ] isInKer twice u × (fst p u ≡ fst p x)
          z = M.subtract x u h (homPresℤ· p s (pos k)
            ∙ cong (pos k ℤ[ C₂ ]·_) zero ∙ rUnitℤ· C₂ (pos k))

    module Descend {Y : Group₀} (comm : Comm Y) (E : GroupHom G Y) (r : GroupHom Y C₂)
      (commute : (x : fst G) → fst r (fst E x) ≡ fst p x)
      (m : ℕ) (size : 2 * m ≡ suc d) (kills : Period m Y (fst E s)) where
      private
        module U = GroupStr (snd Y)
        abstract
          killed : (x : Ker p) → Period m Y (fst E (fst x))
          killed x = subst (Period m Y) (cong (fst E) (express x)) (subst (Period m Y)
            (sym (homPresℤ· E s (pos n)))
            (send {n = m} (Torsion.scale Y comm n) (fst E s) kills))
            where
            n : ℕ
            n = fst (index x)
        include : GroupHom (kerGroup p) G
        include = fst , makeIsGroupHom (λ _ _ → refl)

        abstract
          trivial : (x : Ker p) → Period 2 G (fst x) → isInKer E (fst x)
          trivial x h = let u , a = K.divide 1 m size x (kerGroup≡ p h) in cong (fst E) (sym (cong fst a))
            ∙ cong (fst E) (homPresℤ· include u (pos m))
            ∙ homPresℤ· E (fst u) (pos m) ∙ killed u

          unique : (x y : Section p) → fst E (fst x) ≡ fst E (fst y)
          unique (x , a , b) (y , h , k) = GroupTheory.·CancelL Y (U.inv (fst E x))
            (U.·InvL _ ∙ sym (sym (cong (U._· fst E y) (presinv (snd E) x))
              ∙ sym (pres· (snd E) _ y) ∙ trivial (u , v) t))
            where
            u : fst G
            u = A.inv x A.· y
            v : isInKer p u
            v = pres· (snd p) (A.inv x) y ∙ cong₂ B._·_ (presinv (snd p) x ∙ cong B.inv b) k ∙ B.·InvL _
            t : Period 2 G u
            t = pres· (snd twice) (A.inv x) y ∙ cong₂ A._·_ (presinv (snd twice) x ∙ cong A.inv a) h ∙ A.·InvL _

        send-on : Section p → Section r
        send-on (x , a , b) = fst E x , send {n = 2} E x a , commute x ∙ b

      abstract
        canonical : T.∥ Section p ∥₁ → Section r
        canonical = T.rec→Set (isSetΣSndProp U.is-set (prop r)) send-on
          λ x y → Σ≡Prop (prop r) (unique x y)

open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.Data.Empty
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemThree.BoundTransfers using (two-candidates-bound; fin-bound)
open import CyclicStabilization using (module Composite)
open import FourteenTopAxes
open import FourteenthCorrection using (A₁₃)
open import FourteenthLifts using (thirteen; fourteen)
open import SuspensionComposition using (iterate)
import FifteenSquareMark as F
import MarkedSigmaSquare as Product
module S = BinaryAxisSection
open IsGroupHom

private
  module A = GroupStr (snd A₁₃)
  module B = GroupStr (snd A₁₄)
  module C = GroupStr (snd A₁₅)
  comm₁₃ = π'-comm 25 {A = S₊∙ 13}
  comm₁₄ = π'-comm 26 {A = S₊∙ 14}
  comm₁₅ = π'-comm 27 {A = S₊∙ 15}

  abstract
    small : {G Y : Group₀} (E : GroupHom G Y) (w : fst G) (k : isInKer E w) →
      ((x : fst G) → isInKer E x → (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ w)) →
      Bound 2 (Ker E)
    small {G} E w k h = two-candidates-bound (GroupStr.1g (snd G) , pres1 (snd E)) (w , k)
      λ { (x , z) → T.∣ Sum.map (kerGroup≡ E) (kerGroup≡ E) (h x z) ∣₁ }

module From (e : GroupEquiv (Axes 2) F.Stable)
  (at-one : fst (fst e) (fone , fzero) ≡ Product.value)
  (exponent : (y : fst F.Stable) → Period 2 F.Stable y)
  (live : Live) where
  open With live
  private
    module M = F.At (detects-square live)
    u = fst (fst e) (fzero , fone)
    snd-bit : GroupHom (Axes 2) C₂
    snd-bit = snd , makeIsGroupHom (λ _ _ → refl)
    read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) snd-bit
    r₁₅ = compGroupHom E₁₅ read
    r₁₄ = compGroupHom E₁₄ r₁₅
    r₁₃ = compGroupHom E₁₃ r₁₄
    q = iterate 26 12 3

    abstract
      base : Bound 2 (Ker read)
      base l xs = T.map (λ { (c , r) → c , λ a b v → kerGroup≡ read
        (sym (secEq (fst e) (fst (xs a))) ∙ cong (fst (fst e))
          (≡-× (r a b v) (snd (xs a) ∙ sym (snd (xs b)))) ∙ secEq (fst e) (fst (xs b))) })
        (fin-bound 2 l (λ a → fst (invEq (fst e) (fst (xs a)))))

      four : Bound 4 (Ker r₁₅)
      four = Composite.bound E₁₅ read base
        (small E₁₅ F.square F.square-suspends-to-zero M.kernel)
      eight₀ : Bound 8 (Ker r₁₄)
      eight₀ = Composite.bound E₁₄ r₁₅ four
        (small E₁₄ Q₁₄.w Q₁₄.killed (Q₁₄.kernel first-live))
      sixteen₀ : Bound 16 (Ker r₁₃)
      sixteen₀ = Composite.bound E₁₃ r₁₄ eight₀
        (small E₁₃ Q₁₃.w Q₁₃.killed (Q₁₃.kernel second-live))

      square-zero : isInKer r₁₃ σ²₁₃
      square-zero = cong (fst read) (stabilizes ∙ sym at-one) ∙ cong snd (retEq (fst e) (fone , fzero))

      two-live : pos 2 ℤ[ A₁₅ ]· σ²₁₅ ≡ 1π' 29 → Cubical.Data.Empty.⊥
      two-live t = detects-square live (sym (top (detects-square live)) ∙ t)

    module X = S.At comm₁₃ r₁₃ 15 σ²₁₃ sixteen square-zero sixteen₀ (8 , tt) tt live
    module Y = S.At comm₁₄ r₁₄ 7 σ²₁₄ eight square-zero eight₀ (4 , tt) tt nonzero
    module Z = S.At comm₁₅ r₁₅ 3 σ²₁₅ fourth square-zero four (2 , tt) tt two-live
    module U = X.Split q (λ z → Product.nonzero (sym stabilizes ∙ z)) exponent
    module V = X.Descend comm₁₄ E₁₃ r₁₄ (λ _ → refl) 8 refl eight

    abstract
      low : T.∥ S.Section r₁₃ ∥₁
      low = T.map (λ { (x , t) → U.adjust x (cong (fst read) t ∙ cong snd (retEq (fst e) (fzero , fone))) })
        (compSurjective E₁₃ (iterate 27 13 2) thirteen
          (compSurjective E₁₄ E₁₅ fourteen F.suspension-onto) u)
    mid = V.canonical low
    high : S.Section r₁₅
    high = fst E₁₄ (fst mid) , send {n = 2} E₁₄ (fst mid) (fst (snd mid)) , snd (snd mid)

  module Fourteen = Y.With mid
  module Fifteen = Z.With high
  twenty-eight-fourteen = Fourteen.chart
  twenty-nine-fifteen = Fifteen.chart

  abstract
    marked : T.∥ Σ[ c ∈ GroupEquiv (Axes 16) A₁₃ ]
      (fst (fst c) (fone , fzero) ≡ σ²₁₃) × (fst (fst c) ((8 , tt) , fzero) ≡ Q₁₃.w) ∥₁
    marked = T.map (λ z → X.With.chart z , (A.·IdR _ ∙ A.·IdR _) , (A.·IdR _ ∙ second-mark)) low

    twenty-seven-thirteen : T.∥ GroupEquiv (Axes 16) A₁₃ ∥₁
    twenty-seven-thirteen = T.map fst marked

    first : fst (fst twenty-eight-fourteen) (fone , fzero) ≡ σ²₁₄
    first = B.·IdR _ ∙ B.·IdR _

    second : fst (fst twenty-nine-fifteen) (fone , fzero) ≡ σ²₁₅
    second = C.·IdR _ ∙ C.·IdR _

    compatible : fst E₁₄ (fst (fst twenty-eight-fourteen) (fzero , fone)) ≡
      fst (fst twenty-nine-fifteen) (fzero , fone)
    compatible = cong (fst E₁₄) (B.·IdL _ ∙ B.·IdR (fst mid))
      ∙ sym (C.·IdL _ ∙ C.·IdR (fst high))
