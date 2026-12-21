{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthUpperCharts where

-- The two end groups have distinguished generators. The loop-space
-- detector splits the middle extension. Normalize the second generator
-- by requiring its binary coordinate to vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesDescent using (module Tiny)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import StemThree.CyclicPower using (module Generated)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import NineJamesFour using (C₂; K; module Mark)
import BinaryAdjustment
import TwelfthDetector as Detect
open import TwelfthUpper using (module Diagram; module Obstructions; module CriticalSquare)
import WhiteheadReadout as W
import TwelfthStabilization as St
open import TwelfthStem using (module Bounds)
import TwelfthTenChart
open Diagram
open Obstructions using (W₁₃; W₁₂η; η₂₃)
open IsGroupHom

private
  module Axis (G : Group₀) (small : Bound 2 (fst G))
    (x : fst G) (live : ¬ (x ≡ GroupStr.1g (snd G))) where
    module X = GroupStr (snd G)

    twice : pos 2 ℤ[ G ]· x ≡ X.1g
    twice = cong (x X.·_) (X.·IdR x) ∙ Tiny.square G small x
    module P = Generated G x 1 twice

    injective : isInjective P.hom
    injective (0 , _) p = refl
    injective (1 , _) p = Empty.rec (live (sym (X.·IdR x) ∙ p))
    injective (2 , ())

    chart : GroupEquiv C₂ G
    chart = (P.map , finite-equivalence X.is-set small P.map
      (isInjective→isMono P.hom injective)) , snd P.hom

    at-one : fst (fst chart) (1 , tt) ≡ x
    at-one = X.·IdR x

module At (nz : Bounds.Nonzero) where
  private
    -- E₁₀ vanishes, so the two James columns give sharp bounds
    -- directly. This avoids counting backwards from the stable stem.
    module Count where
      eleven : Bound 2 (fst A₁₁)
      eleven = Bounds.eleven 1 (λ l f → T.∣ (λ _ → (0 , tt)) ,
        (λ i j _ → TwelfthTenChart.zero (f i) ∙ sym (TwelfthTenChart.zero (f j))) ∣₁)
      twelve : Bound 4 (fst A₁₂)
      twelve = Bounds.twelve 2 eleven
      thirteen : Bound 2 (fst A₁₃)
      thirteen = Bounds.thirteen nz twelve
    module X = GroupStr (snd A₁₁)
    module Y = GroupStr (snd A₁₂)
    module Z = GroupStr (snd A₁₃)
    module Last = Axis A₁₃ Count.thirteen W₁₃ CriticalSquare.nonzero

  -- Use the unique lift and its James value directly. Both
  -- precede the choice of a second generator on the next sphere.
  generator : fst A₁₁
  generator = W.β

  opaque
    suspension : fst E₁₁ generator ≡ W₁₂η
    suspension = W.suspends

    james : fst H₁₁ generator ≡ Obstructions.Next.one
    james = W.reads nz

    nonzero : ¬ (generator ≡ X.1g)
    nonzero p = nz (sym suspension ∙ cong (fst E₁₁) p ∙ pres1 (snd E₁₁))

  private module First = Axis A₁₁ Count.eleven generator nonzero

  eleven : GroupEquiv C₂ A₁₁
  eleven = First.chart
  thirteen : GroupEquiv C₂ A₁₃
  thirteen = Last.chart

  eleven-one : fst (fst eleven) (1 , tt) ≡ generator
  eleven-one = First.at-one

  thirteen-one : fst (fst thirteen) (1 , tt) ≡ W₁₃
  thirteen-one = Last.at-one

  module Middle = Mark A₁₂ W₁₂η

  private
    detection = Detect.detector TwelfthTenChart.zero

  coordinate = fst detection
  opaque
    killed : fst E₁₂ (fst E₁₁ generator) ≡ Z.1g
    killed = cong (fst E₁₂) suspension ∙ Twelve.Current.killed η₂₃

  module Correction = BinaryAdjustment.At E₁₁ H₁₂ E₁₂ Eleven.exact coordinate
    (snd detection) generator nonzero (Eleven.suspends generator) killed
  module Normal = Correction.For Obstructions.Top.one W₁₃

  opaque
    first-bit : fst coordinate W₁₂η ≡ (1 , tt)
    first-bit = cong (fst coordinate) (sym suspension) ∙ Correction.bit

    exponent : (x : fst A₁₂) → pos 2 ℤ[ A₁₂ ]· x ≡ Y.1g
    exponent x = T.rec (Y.is-set _ _) (λ { (u , q) →
      sym q ∙ cong (fst E₁₁) (snd detection u (cong (fst coordinate) q ∙ homPresℤ· coordinate x (pos 2)
        ∙ bit (fst coordinate x))) ∙ pres1 (snd E₁₁) })
      (Obstructions.Top.twice x)
      where
      bit : (i : Fin 2) → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)
      bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)} refl refl

    lifts : Obstructions.Mark₁₃
    lifts = Obstructions.mark-thirteen (St.With.separate-top nz)

  module WithLift (x : fst A₁₂) (p : fst E₁₂ x ≡ W₁₃) where
    opaque
      live : ¬ (x ≡ Y.1g)
      live e = CriticalSquare.nonzero (sym p ∙ cong (fst E₁₂) e ∙ pres1 (snd E₁₂))

      different : ¬ (x ≡ W₁₂η)
      different e = CriticalSquare.nonzero (sym p ∙ cong (fst E₁₂) e ∙ Twelve.Current.killed η₂₃)

    module Chart = Middle.With (π'-comm 22 {A = S₊∙ 12}) Count.twelve nz (exponent W₁₂η) x live different

    module Split = Chart.Binary (exponent x)

    chart : GroupEquiv K A₁₂
    chart = fst Split.equivalence

    first : fst (fst chart) ((1 , tt) , (0 , tt)) ≡ W₁₂η
    first = snd Split.equivalence

    second : fst (fst chart) ((0 , tt) , (1 , tt)) ≡ x
    second = Split.on-lift

  MarkedChart = Σ[ a ∈ Middle.Split ]
    let y = fst (fst (fst a)) ((0 , tt) , (1 , tt)) in
    (fst E₁₂ y ≡ W₁₃) × (fst H₁₂ y ≡ Obstructions.Top.one)

  private
    chosen = Normal.choose lifts

  second-generator : fst A₁₂
  second-generator = fst chosen

  opaque
    second-suspension : fst E₁₂ second-generator ≡ W₁₃
    second-suspension = fst (snd chosen)

    second-james : fst H₁₂ second-generator ≡ Obstructions.Top.one
    second-james = fst (snd (snd chosen))

    second-bit : fst coordinate second-generator ≡ (0 , tt)
    second-bit = snd (snd (snd chosen))

    unique : (x : fst A₁₂) → fst coordinate x ≡ (0 , tt) →
      fst H₁₂ x ≡ Obstructions.Top.one → x ≡ second-generator
    unique x p q = Correction.distinguish x second-generator (p ∙ sym second-bit) (q ∙ sym second-james)

  module Canonical = WithLift second-generator second-suspension

  twelve : GroupEquiv K A₁₂
  twelve = Canonical.chart

  twelve-first : fst (fst twelve) ((1 , tt) , (0 , tt)) ≡ W₁₂η
  twelve-first = Canonical.first

  twelve-second : fst (fst twelve) ((0 , tt) , (1 , tt)) ≡ second-generator
  twelve-second = Canonical.second

  marked : MarkedChart
  marked = Canonical.Split.equivalence ,
    (cong (fst E₁₂) twelve-second ∙ second-suspension) ,
    (cong (fst H₁₂) twelve-second ∙ second-james)
