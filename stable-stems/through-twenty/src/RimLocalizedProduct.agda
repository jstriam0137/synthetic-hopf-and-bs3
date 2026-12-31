{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLocalizedProduct where

-- The two axes, the mixed cell and the square cell suffice in
-- cohomology through degree 22 for all coefficients killed by three.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import StemSeven.TorsionTransfer using (inverse)

private module RimCohomology where
  -- With coefficients killed by three, the low nonzero columns of the
  -- relative fibre are 7, 10, 17 and 20. The two cofiber presentations
  -- alternate, starting with the degree-two Moore comparison.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Isomorphism using (isoToEquiv )
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  import Cubical.HITs.Susp
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import TernaryCohomology
  open import TernaryCone using (module Along)
  open import TernarySuspension using (module Shift; sphere)
  open import TernaryComparisonRows
  open import RimBundle using (F; Y; X₀; X₁; X₂; j; relative; fibre; total; s; top)
  import RimSphere as R
  import RimPairMoore as Model
  import QuaternionicAxes as Axis
  import QuaternionicRim as Lift'
  import DegreeMagnitude
  import MooreUnitCoefficients as Moore
  open import RimDesuspension using (d; Marked; marked; module Pair)

  private
    unshift : (r n : ℕ) {X : Type₀} → Quiet (Cubical.HITs.Susp.Susp^' r X) (suc (r + n)) → Quiet X (suc n)
    unshift zero n q = q
    unshift (suc r) n {X} q = unshift r n {X} (Shift.back _ _ q)

    module A (v : Lift'.Lift) (w : Model.V) (a : Marked (Pair.j ∘∙ w))
             (root : fst (Model.Axes.model v w a) (ptSn 14) ≡ ptSn 14) where
      module B = Model.Axes v
      g : S₊∙ 14 →∙ S₊∙ 14
      g = fst (B.model w a) , root
      module M = Moore.At 12 3 2 (inverse 3 2 2 1 refl) g
        (DegreeMagnitude.sign 13 g (fst (snd (B.model w a))))
      τ = fst (Model.identify w a) ∘ fst (snd (snd (B.model w a)))
      cτ : isConnectedFun 17 τ
      cτ = isConnectedComp _ _ 17 (isEquiv→isConnected _ (snd (Model.identify w a)) 17)
        (snd (snd (snd (B.model w a))))
      abstract
        vanishing : (n : ℕ) → Quiet (P.cofib (fst g)) (suc n)
        vanishing n H a = isOfHLevelRespectEquiv 0
          (isoToEquiv (S.setTruncIso (equivToIso (_ , M.acyclic H a (suc n)))))
          (isOfHLevelRetractFromIso 0 Tr.setTruncTrunc2Iso
            (isConnectedSubtr' n 2 (isConnectedEM (suc n))))
        remove : (n r : ℕ) → r + (3 + n) ≡ 9 → Quiet (P.cofib d) (suc n)
        remove n r e = unshift 8 n {P.cofib d} (carry (9 + n) τ (through _ _
          (isConnectedFunSubtr (11 + n) r τ (subst (λ k → isConnectedFun k τ)
            (sym (Cubical.Data.Nat.+-assoc r 8 (3 + n) ∙ cong (_+ (3 + n)) (Cubical.Data.Nat.+-comm r 8)
              ∙ sym (Cubical.Data.Nat.+-assoc 8 r (3 + n)) ∙ cong (8 +_) e)) cτ))) (vanishing (8 + n)))

    abstract
      moore : (n r : ℕ) → r + (3 + n) ≡ 9 → Quiet (P.cofib d) (suc n)
      moore n r e H a = T.rec2 isPropIsContr (λ { v (w , t) → Tr.rec isPropIsContr
        (λ p → A.remove v w t p n r e H a)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 13 (sphereConnected 14)) _ _)) }) Lift'.exists marked

      d-connected : isConnectedFun 6 d
      d-connected = isConnectedComp (fst Axis.b) _ 6
        (isConnectedFunSubtr 6 1 _ Axis.b-connected)
        (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3))

      y₃ : Line Y 3
      y₃ = Along.left d 3 (through 3 d (isConnectedFunSubtr 5 1 d d-connected)) (sphere 2)

      y₄ : Quiet Y 4
      y₄ = Along.reduce d 4 (high 2 0) (moore 3 3 refl)

      y₅ : Quiet Y 5
      y₅ = Along.reduce d 5 (high 2 1) (moore 4 2 refl)

      y₆ : Quiet Y 6
      y₆ = Along.reduce d 6 (high 2 2) (moore 5 1 refl)

      y₇ : Quiet Y 7
      y₇ = Along.reduce d 7 (high 2 3) (moore 6 0 refl)

    Q = typ R.Q
    a = fst R.M.rim

    abstract
      gap : (i k : ℕ) → Quiet (S₊ (suc i)) (2 + i + k)
      gap i k = subst (Quiet (S₊ (suc i))) (Cubical.Data.Nat.+-comm (suc k) (suc i) ∙
        cong suc (Cubical.Data.Nat.+-suc i k)) (high i k)

      silent : (n : ℕ) → Quiet Y (suc n) → Quiet F (8 + n)
      silent n z = Along.reduce a (8 + n) (gap 6 n)
        (Shift.back Q (7 + n) (via (9 + n) (invEquiv R.quotient) (shifted 8 n Y z)))

      line : (n : ℕ) → Line Y (3 + n) → Line F (10 + n)
      line n z = Step.Above.down a (ptSn 7) (8 + n) (idEquiv _)
        (Shift.invert Q (9 + n) (place (11 + n) (invEquiv R.quotient) (lift 8 (2 + n) Y z)))
        (gap 6 (1 + n)) (gap 6 (2 + n))

      relative-gap : (n : ℕ) → Quiet Y (suc n) → Quiet X₂ (5 + n)
      relative-gap n z = Along.reduce s (5 + n) (gap 3 n)
        (via (5 + n) (invEquiv top) (shifted 4 n Y z))

      projection : (n : ℕ) → Quiet F (4 + n) → Quiet Y (suc n) → Quiet Y (4 + n)
      projection n z p = Shift.back Y (3 + n) (via (5 + n) (compEquiv (Step.e j (invEq fibre (pt R.W)) 0)
        (Cubical.HITs.Susp.congSuspEquiv fibre)) (Step.quiet (P.inr {g = j}) (j (invEq fibre (pt R.W))) (3 + n)
          (via (5 + n) (invEquiv relative) (relative-gap n p))
          (via (4 + n) (invEquiv total) z)))

  abstract
    seven : Line F 7
    seven = Along.left a 7 (through 7 a (isConnectedFunSubtr 9 1 _ R.M.rim-connected)) (sphere 6)

    eight : Quiet F 8
    eight = silent 0 (low 0 (isConnectedSubtr 3 1 Axis.y-connected))

    nine : Quiet F 9
    nine = silent 1 (low 1 Axis.y-connected)

    ten : Line F 10
    ten = line 0 y₃

    eleven : Quiet F 11
    eleven = silent 3 y₄

    twelve : Quiet F 12
    twelve = silent 4 y₅

    thirteen : Quiet F 13
    thirteen = silent 5 y₆

    fourteen : Quiet F 14
    fourteen = silent 6 y₇

  private
    x = invEq fibre (pt R.W)

    abstract
      y₈ : Quiet Y 8
      y₈ = projection 4 eight y₅

      y₉ : Quiet Y 9
      y₉ = projection 5 nine y₆

      y₁₀ : Line Y 10
      y₁₀ = place 10 fibre (Step.Above.right j x 8 relative
        (relative-gap 5 y₆) (relative-gap 6 y₇) (place 10 (invEquiv total) ten))

      y₁₁ : Quiet Y 11
      y₁₁ = projection 7 eleven y₈

      y₁₂ : Quiet Y 12
      y₁₂ = projection 8 twelve y₉

      relative-line : Line X₂ 14
      relative-line = Step.Above.down s (ptSn 4) 12 top (lift 4 9 Y y₁₀) (high 3 8) (high 3 9)

      y₁₃ : Line Y 13
      y₁₃ = place 13 fibre (Shift.invert X₀ 12 (Step.Above.lower
        (P.inr {g = j}) (j x) 12 (Step.e j x 0)
        (place 14 (invEquiv relative) relative-line) (via 13 (invEquiv total) thirteen)
        (via 14 (invEquiv total) fourteen)))

  abstract
    fifteen : Quiet F 15
    fifteen = silent 7 y₈

    sixteen : Quiet F 16
    sixteen = silent 8 y₉

    seventeen : Line F 17
    seventeen = line 7 y₁₀

    eighteen : Quiet F 18
    eighteen = silent 10 y₁₁

    nineteen : Quiet F 19
    nineteen = silent 11 y₁₂

    twenty : Line F 20
    twenty = line 10 y₁₃

    twenty-one : Quiet F 21
    twenty-one = silent 13 (projection 10 fourteen y₁₁)

    twenty-two : Quiet F 22
    twenty-two = silent 14 (projection 11 fifteen y₁₂)

  -- At the next step the two degree-17 groups are both lines.
  -- A relative representative of the mixed class will decide the map.
  module Mixed where
    abstract
      fibre-seven : Quiet X₀ 7
      fibre-seven = via 7 (invEquiv fibre) y₇

      absolute-gap : Quiet X₁ 16
      absolute-gap = via 16 (invEquiv total) sixteen

      absolute-line : Line X₁ 17
      absolute-line = place 17 (invEquiv total) seventeen

      quotient-line : Line (P.cofib j) 17
      quotient-line = place 17 (invEquiv relative)
        (Step.Above.down s (ptSn 4) 15 top (lift 4 12 Y y₁₃) (high 3 11) (high 3 12))

      twenty-three : Quiet X₀ 16 → Quiet F 23
      twenty-three h = silent 15 (via 16 fibre h)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import StemSeven.JamesReading using (module M)
open import RimDesuspension using (F; module Pair; axis)
open import RimAxisSquare using (module B)
open import TernaryCohomology using (C; Quiet)
open import TernaryCup using (three)
open import RimProductComparison using (Columns)
open import RimProductRealization public using (Model; Comparison)
import RimProductRealization
import RimMixedGap
import RimBundle as Bundle
import RimProductMap as PM
import RimBound19
module R = RimCohomology
import MooreUnitCoefficients as Moore
import LowMoore
open import Cubical.Data.Unit using (tt)

abstract
  connected : isConnected 8 (typ F)
  connected = isConnectedFun→isConnected 8 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 7
    (isConnectedFunSubtr 7 3 _ M.rim-connected)
    (isConnected→isConnectedFun 8 (sphereConnected 7)))

  columns : Columns (typ F)
  Columns.f₇ columns = R.seven
  Columns.f₈ columns = R.eight
  Columns.f₉ columns = R.nine
  Columns.f₁₀ columns = R.ten
  Columns.f₁₁ columns = R.eleven
  Columns.f₁₂ columns = R.twelve
  Columns.f₁₃ columns = R.thirteen
  Columns.f₁₄ columns = R.fourteen
  Columns.f₁₅ columns = R.fifteen
  Columns.f₁₆ columns = R.sixteen
  Columns.f₁₇ columns = R.seventeen
  Columns.f₁₈ columns = R.eighteen
  Columns.f₁₉ columns = R.nineteen
  Columns.f₂₀ columns = R.twenty
  Columns.f₂₁ columns = R.twenty-one
  Columns.f₂₂ columns = R.twenty-two

private
  e = B.e
  abstract
    unit : (n : ℕ) → isEquiv (λ (f : Cubical.HITs.Sn.S₊ 10 → EM C n) → f ∘ fst e)
    unit = Moore.At.equivalence 8 3 8 (inverse 3 8 2 5 refl) e
      (pos 8 , refl , LowMoore.Space.suspended 8 8) C three

Chart : Type₁
Chart = Σ[ j ∈ (Model →∙ F) ] (isConnectedFun 4 (fst j) × Comparison j)

-- Keep the first axis for projecting degree 22 to the four-sphere.
Marked : Type₁
Marked = Σ[ h ∈ Chart ] ((x : S₊ 7) → fst (fst h) (PM.mixed (x , north)) ≡ fst M.rim x)

private
  module At (b : S₊∙ 10 →∙ F) (cb : isConnectedFun 13 (fst (Pair.j ∘∙ b))) where
    module A = RimProductRealization.At connected columns M.rim b M.rim-connected cb e unit
    make : A.B.Chart → Marked
    make h = (A.Mark.map h ,
      isConnectedFunCancel' (fst (A.Mark.map h)) (λ _ → tt) 4
        (isConnected→isConnectedFun 5 (isConnectedSubtr 5 3 connected))
        (isConnected→isConnectedFun 4 (isConnectedSubtr 4 4 PM.A.connected)) ,
      A.Mark.equivalence h) , A.B.Chart.mx h

    abstract
      enough : T.∥ Marked ∥₁
      enough = T.map make (T.rec2 T.squash₁
        (λ { (m , l , r) (n , p , q) → A.B.Ext.exists m l r n p q })
        (RimBound19.Products.mixed b) (RimBound19.Products.square b))

      gap : Quiet (typ F) 23
      gap V k = T.rec isPropIsContr (λ { (m , l , r) →
        R.Mixed.twenty-three
          (RimMixedGap.At.Given.gap three (fst M.rim) (fst b) M.rim-connected cb e (unit 17) m l r
            Bundle.j Bundle.total R.Mixed.fibre-seven R.Mixed.absolute-gap
            R.Mixed.absolute-line R.Mixed.quotient-line) V k }) (RimBound19.Products.mixed b)

abstract
  marked : T.∥ Marked ∥₁
  marked = T.rec T.squash₁ (λ { (b , c) → At.enough b c }) axis

  exists : T.∥ Chart ∥₁
  exists = T.map fst marked

  twenty-three : Quiet (typ F) 23
  twenty-three V k = T.rec isPropIsContr (λ { (b , c) → At.gap b c V k }) axis
