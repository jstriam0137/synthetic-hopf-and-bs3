{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicGenerator where

-- The correction in the cubic James calculation is ambiguous on S⁵.
-- Its triple has a unique lift in the 3-torsion of π₁₄(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; _≃_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isMono; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (Period)
open import BinaryExponent using (commute)
open import ElevenCubic using (A; D; H; target)
open import ElevenPrimary using (nine)
open import ElevenStability using (Stable)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open import Cubical.Data.Nat using (snotz)
open import ElevenThreePrimary using (Root; roots; through; x; u; triple; nonzero; module OnFive)
import ElevenChart
import ThreeOnThree as Low
import RimThree as S
import BetaOne as B
open IsGroupHom using (pres1)

private
  module L = GroupStr (snd Low.Small.group)
  module G = GroupStr (snd A)
  module U = GroupStr (snd S.D)
  include : GroupHom ElevenChart.Small.group A
  include = fst , makeIsGroupHom (λ _ _ → refl)
  j : GroupHom Low.Small.group A
  fst j y = fst through (fst y)
  snd j = makeIsGroupHom (λ v w → IsGroupHom.pres· (snd through) (fst v) (fst w))
  one : fst (ℤGroup/ 3)
  one = 1 , tt
  -- If an integer fixes a nonzero class of order three, it fixes
  -- every class of order dividing three.
  module Detect (X : Group₀) (v : fst X) (period₃ : Period 3 X v)
    (live₃ : ¬ (v ≡ GroupStr.1g (snd X))) where
    module P = Generated X v 2 period₃
    module M = GroupStr (snd X)

    opaque
      detects : isMono P.hom
      detects = Low.Triple.For.mono tt P.hom nz nz
        where
        nz : ¬ (fst P.hom one ≡ M.1g)
        nz e = live₃ (sym (M.·IdR v) ∙ e)

      fixes : (n : ℕ) → pos n ℤ[ X ]· v ≡ v → {Y : Group₀} (a : fst Y) →
        Period 3 Y a → pos n ℤ[ Y ]· a ≡ a
      fixes n p {Y} a period = cong (pos n ℤ[ Y ]·_) (sym unit)
        ∙ sym (homPresℤ· f one (pos n)) ∙ cong (fst f) index ∙ unit
        where
        f : GroupHom (ℤGroup/ 3) Y
        f = Generated.hom Y a 2 period
        unit : fst f one ≡ a
        unit = GroupStr.·IdR (snd Y) a
        index : pos n ℤ[ ℤGroup/ 3 ]· one ≡ one
        index = detects {pos n ℤ[ ℤGroup/ 3 ]· one} {one}
          (homPresℤ· P.hom one (pos n) ∙ cong (pos n ℤ[ X ]·_) (M.·IdR v)
            ∙ p ∙ sym (M.·IdR v))

  opaque
    injects : (w : Root) → isMono j
    injects w {a} {b} p = sym (secEq e a) ∙ cong (fst e)
      (inj {invEq e a} {invEq e b} (cong (fst j) (secEq e a) ∙ p
        ∙ cong (fst j) (sym (secEq e b)))) ∙ secEq e b
      where
      e : fst (ℤGroup/ 3) ≃ fst Low.Small.group
      e = fst (OnFive.low w)
      f : GroupHom (ℤGroup/ 3) A
      f = compGroupHom (GroupEquiv→GroupHom (OnFive.low w)) j
      nz : ¬ (fst f one ≡ G.1g)
      nz q = triple w (snd (snd w) ∙ cong (fst through) (sym (OnFive.low-at-one w)) ∙ q)
      inj : isMono f
      inj = Low.Triple.For.mono tt f nz nz

opaque
  common-triple : (v w : Root) → pos 3 ℤ[ A ]· x v ≡ pos 3 ℤ[ A ]· x w
  common-triple v w = cong (pos 3 ℤ[ A ]·_) (sym a) ∙ commute A 3 n (x w)
    ∙ Detect.fixes D target (B.three 8) (B.nonzero 8) n fixed {Y = A} (pos 3 ℤ[ A ]· x w) (sym (multiply A (x w) 3 3) ∙ nine w)
    where
    e : fst (ℤGroup/ 9) ≃ fst ElevenChart.Small.group
    e = fst (OnFive.chart w)
    n : ℕ
    n = fst (invEq e (x v , nine v))
    a : pos n ℤ[ A ]· x w ≡ x v
    a = sym (homPresℤ· include (ElevenChart.Mark.y 1 (OnFive.mark w)) (pos n))
      ∙ cong fst (secEq e (x v , nine v))
    fixed : pos n ℤ[ D ]· target ≡ target
    fixed = cong (pos n ℤ[ D ]·_) (sym (snd (fst w)))
      ∙ sym (homPresℤ· H (x w) (pos n)) ∙ cong (fst H) a ∙ snd (fst v)

  independent : (v w : Root) → fst (snd v) ≡ fst (snd w)
  independent v w = injects w {fst (snd v)} {fst (snd w)}
    (sym (snd (snd v)) ∙ common-triple v w ∙ snd (snd w))

point : fst Low.Small.group
point = T.rec→Set L.is-set (λ w → fst (snd w)) independent roots

generator : fst S.D
generator = fst point

opaque
  computes : (w : Root) → generator ≡ u w
  computes w = cong fst (cong (T.rec→Set L.is-set (λ v → fst (snd v)) independent)
    (T.squash₁ roots T.∣ w ∣₁))

  relation : (w : Root) → pos 3 ℤ[ A ]· x w ≡ fst through generator
  relation w = snd (snd w) ∙ cong (fst through) (sym (computes w))

  live : ¬ (generator ≡ U.1g)
  live p = T.rec Empty.isProp⊥ (λ w → nonzero w (sym (computes w) ∙ p)) roots

private
  module Q = Generated Low.Small.group point 2 (kerGroup≡ Low.Small.scale (snd point))
  nz : ¬ (fst Q.hom one ≡ L.1g)
  nz p = live (sym (U.·IdR generator) ∙ cong fst p)

chart : GroupEquiv (ℤGroup/ 3) Low.Small.group
chart = Low.Triple.For.chart tt Q.hom nz nz Low.small

at-one : fst (fst (fst chart) one) ≡ generator
at-one = U.·IdR _
-- A choice of *any* element of order nine suffices. Use it as a
-- temporary coordinate to take a third root, then recover the
-- orientation of the cubic invariant from the fixed triple.
bottom : fst A
bottom = fst through generator

opaque
  killed : Period 3 A bottom
  killed = send through generator (snd point)

  nontrivial : ¬ (bottom ≡ G.1g)
  nontrivial p = T.rec Empty.isProp⊥ (λ w → triple w (relation w ∙ p)) roots

  oriented : (a : fst A) → pos 3 ℤ[ A ]· a ≡ bottom → fst H a ≡ target
  oriented a p = T.rec (GroupStr.is-set (snd D) _ _) step roots
    where
    t : Period 9 A a
    t = multiply A a 3 3 ∙ cong (pos 3 ℤ[ A ]·_) p ∙ killed
    step : (w : Root) → fst H a ≡ target
    step w = cong (fst H) (sym multiple) ∙ homPresℤ· H (x w) (pos n)
      ∙ cong (pos n ℤ[ D ]·_) (snd (fst w))
      ∙ Detect.fixes A bottom killed nontrivial n same {Y = D} target (B.three 8)
      where
      e : fst (ℤGroup/ 9) ≃ fst ElevenChart.Small.group
      e = fst (OnFive.chart w)
      n : ℕ
      n = fst (invEq e (a , t))
      multiple : pos n ℤ[ A ]· x w ≡ a
      multiple = sym (homPresℤ· include (ElevenChart.Mark.y 1 (OnFive.mark w)) (pos n))
        ∙ cong fst (secEq e (a , t))
      same : pos n ℤ[ A ]· bottom ≡ bottom
      same = cong (pos n ℤ[ A ]·_) (sym (relation w)) ∙ commute A n 3 (x w)
        ∙ cong (pos 3 ℤ[ A ]·_) multiple ∙ p

from-triple : (a : fst A) → pos 3 ℤ[ A ]· a ≡ bottom → Root
from-triple a p = (a , oriented a p) , point , p

from-order : ElevenChart.Order Stable → Root
from-order o = from-triple (fst (fst y)) (cong fst (snd y))
  where
  e : GroupEquiv (ℤGroup/ 9) ElevenChart.Small.group
  e = ElevenChart.Mark.chart 1 (ElevenChart.pull o) OnFive.C.small
  t : fst ElevenChart.Small.group
  t = bottom , multiply A bottom 3 3 ∙ cong (pos 3 ℤ[ A ]·_) killed
    ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· A (pos 3)
  y = Chart.divide 8 ElevenChart.Small.group e 2 3 refl t (kerGroup≡ ElevenChart.Small.scale killed)

-- An unmarked integral equivalence recovers an element of order nine.
from-chart : GroupEquiv (ℤGroup/ 504) Stable → Root
from-chart e = from-order (y , period , exact)
  where
  module E = Chart 503 Stable e
  y : fst Stable
  y = pos 56 ℤ[ Stable ]· E.generator
  period : Period 9 Stable y
  period = sym (multiply Stable E.generator 9 56) ∙ E.period E.generator
  exact : ¬ Period 3 Stable y
  exact p = snotz (E.detect 168 (multiply Stable E.generator 3 56 ∙ p))

-- Count the residual choices. On the subgroup of order nine the
-- equation 3a = bottom is a fibre with a specified cyclic action.
open import Cubical.Foundations.Equiv using (compEquiv; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import CyclicSubgroup

module Fibre where
  private
    module Small = ElevenChart.Small
    module M = GroupStr (snd Small.group)
    c : Comm Small.group
    c a b = kerGroup≡ Small.scale (π'-comm 14 {A = S₊∙ 5} (fst a) (fst b))

    z : fst Small.group
    z = bottom , multiply A bottom 3 3 ∙ cong (pos 3 ℤ[ A ]·_) killed
      ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· A (pos 3)

    module Factor = CyclicSubgroup.Factor 1 2 8 refl Small.group c z
    module J = Torsion Small.group c 3
    P : fst Small.group → Type₀
    P a = fst J.scale a ≡ z
    prop : (a : fst Small.group) → isProp (P a)
    prop a = M.is-set _ _
    R = Σ[ a ∈ fst Small.group ] P a

    abstract
      extends : (w : Root) → pos 3 ℤ[ Small.group ]· fst (fst (OnFive.chart w)) (1 , tt) ≡ z
      extends w = kerGroup≡ Small.scale
        (cong (pos 3 ℤ[ A ]·_) (OnFive.at-one w) ∙ relation w)

      act : (r : R) (a : fst (kerGroup J.scale)) → P (fst r M.· fst a)
      act r a = IsGroupHom.pres· (snd J.scale) _ _
        ∙ cong₂ M._·_ (snd r) (snd a) ∙ M.·IdR _

    module Kernel = Factor.Marked (T.map (λ w → OnFive.chart w , extends w) roots)
    module O = CyclicSubgroup.Orbit J.scale z P prop (λ _ p → p) act

    forward : Root → R
    forward w = (x w , nine w) , kerGroup≡ Small.scale (relation w)

    back : R → Root
    back ((a , t) , p) = from-triple a (cong fst p)

    abstract
      determined : (r s : Root) → x r ≡ x s → r ≡ s
      determined r s p = Σ≡Prop (λ a t u → Σ≡Prop (λ _ → G.is-set _ _)
        (independent (a , t) (a , u))) (Σ≡Prop (λ _ → GroupStr.is-set (snd D) _ _) p)

    equivalence : R ≃ Root
    equivalence = isoToEquiv (iso back forward (λ w → determined (back (forward w)) w refl)
      (λ a → Σ≡Prop prop (kerGroup≡ Small.scale refl)))

  enumerate : Root → Fin 3 ≃ Root
  enumerate w = compEquiv (fst Kernel.chart) (compEquiv (O.At.action (forward w)) equivalence)

  abstract
    three : T.∥ Fin 3 ≃ Root ∥₁
    three = T.map enumerate roots

    distinct : ¬ isProp Root
    distinct unique = T.rec Empty.isProp⊥ (λ e → snotz (cong fst
      (sym (retEq e (1 , tt)) ∙ cong (invEq e) (unique _ _) ∙ retEq e (0 , tt)))) three
