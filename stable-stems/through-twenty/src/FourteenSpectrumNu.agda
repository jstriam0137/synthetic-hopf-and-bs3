{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSpectrumNu where

-- The complete degree-(3,11) pairing in the chosen coordinates.
-- Its value at (1,1) splits into the binary and ternary tests
-- already appearing in descent from S⁵.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)

private module FourteenGenerator where
  -- Multiplication by ν on the binary coordinate and multiplication
  -- by 252 on the full eleventh stem read the same parity.

  import Cubical.HITs.PropositionalTruncation as T
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import FourteenthDescent using (Stable)

  private module FourteenShift where
    -- In the four-term sequence ν, σ, ν, 24 both Hopf composites vanish.
    -- The last degree is the order of ν and twice a known exponent of G.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
    open import HigherStems.ScalarComposition using (degree; source-degree)
    open import HigherStems.SuspendedDegree using (suspended-source-degree)
    open import HigherStems.HopfPrimary using (ν; σ; module WithPeriods)
    open import HigherStems.ExistingHopfOrders using (third-period; seventh-period)
    open import SuspensionComposition using (iterate; module Post)
    open import FifthRimPeriod using (period)
    import HigherStems.Toda as Toda
    import NineSpectrumShuffle
    import TodaIndeterminacy
    import MarkedNullHopf as Null
    open ST using (∣_∣₂)

    end = degree 28 24
    module Bracket = Toda.Bracket (σ 10) (ν 21) end
      using (Candidate; Classes; Member; from-null-classes; value)
    post = π'∘∙Hom 29 (ν 11)
    private
      module A = GroupStr (snd Stable)
      module H = WithPeriods third-period seventh-period using (ν-period)
      module S = NineSpectrumShuffle.At (ν 11) (σ 10) (ν 21) end using (module L; module R; module With)
      module R = TodaIndeterminacy.Spheres (σ 10) (ν 21) end

      opaque
        left : ∣ ν 11 ∘∙ σ 10 ∣₂ ≡ 1π' 26
        left = sym (Post.natural 20 13 10 (ν 6) 5 ∣ σ 5 ∣₂)
          ∙ cong (fst (iterate 20 10 5)) Null.opposite ∙ IsGroupHom.pres1 (snd (iterate 20 10 5))

        middle : ∣ σ 10 ∘∙ ν 21 ∣₂ ≡ 1π' 29
        middle = sym (Post.natural 21 18 11 (σ 3) 7 ∣ ν 14 ∣₂)
          ∙ cong (fst (iterate 21 11 7)) Null.full ∙ IsGroupHom.pres1 (snd (iterate 21 11 7))

        last : ∣ ν 21 ∘∙ end ∣₂ ≡ 1π' 29
        last = source-degree 28 24 (ν 21)
          ∙ H.ν-period 21

        shift : (p : S.L.Left) (q : S.R.Left) (r : S.R.Right) →
          A.1g ≡ A.inv (fst post (Bracket.value (q , r)))
        shift p q r = sym (suspended-source-degree 28 24 (S.L.extension p ∘∙ S.L.coextension q)
          ∙ multiply Stable (S.L.value p q) 2 12
          ∙ cong (pos 2 ℤ[ Stable ]·_) (period (S.L.value p q)) ∙ rUnitℤ· Stable (pos 2))
          ∙ S.With.shuffle p q r (isConnectedSubtr 3 14 (sphereConnected 16))
          ∙ cong A.inv (cong (fst post) (R.compare q r))

    opaque
      inhabited : T.∥ Bracket.Candidate ∥₁
      inhabited = Bracket.from-null-classes middle last

      annihilated : (x : Bracket.Classes) → Bracket.Member x → fst post x ≡ 1π' 30
      annihilated x m = T.rec2 (A.is-set _ _)
        (λ { p ((q , r) , e) → sym (cong (fst post) e)
          ∙ sym (GroupTheory.invInv Stable _)
          ∙ cong A.inv (sym (shift p q r)) ∙ GroupTheory.inv1g Stable })
        (Iso.fun ST.PathIdTrunc₀Iso left) m

  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
  open import Cubical.Data.Empty using (⊥)
  open import Cubical.Data.Sum as Sum using (_⊎_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; distrℤ·)
  open import StableStems.Range using (module Stem)
  open import BinaryExponent using (commute)
  open import ThreeByThree using (Period)
  open import FourteenQuaternionicImage using (by-ν; top)
  open import FourteenQuaternionicAxis using (νd; represent)
  open import FourteenthBottom using (twice)
  open FourteenShift using (module Bracket; annihilated; post)
  open import ElevenStability renaming (Stable to G) using ()
  import EleventhStemCandidate as E
  import ElevenCanonicalTwo as D
  import ElevenReversal as R
  import ElevenOrderEight as Order
  open import FourteenCircleThree using (three)
  open import MuProduct using (μη²)

  private
    module V = GroupStr (snd Stable)

    opaque
      step : (H : Group₀) (a : fst H) → Period 2 H a → (n : ℕ) →
        pos (suc (suc n)) ℤ[ H ]· a ≡ pos n ℤ[ H ]· a
      step H a p n = U.·Assoc a a z ∙ cong (U._· z) (cong (a U.·_) (sym (U.·IdR a)) ∙ p)
        ∙ U.·IdL z
        where
        module U = GroupStr (snd H)
        z : fst H
        z = pos n ℤ[ H ]· a

      fourth : Period 2 G (pos 4 ℤ[ G ]· D.d)
      fourth = sym (multiply G D.d 2 4) ∙ E.eight D.candidate

      parity : (n : ℕ) →
        (Period n G (pos 4 ℤ[ G ]· D.d) × Period n Stable νd) ⊎
        ((pos n ℤ[ G ]· (pos 4 ℤ[ G ]· D.d) ≡ μη²) × (pos n ℤ[ Stable ]· νd ≡ νd))
      parity zero = Sum.inl (refl , refl)
      parity (suc zero) = Sum.inr
        (GroupStr.·IdR (snd G) _ ∙ R.identity D.candidate , V.·IdR _)
      parity (suc (suc n)) = Sum.map
        (λ { (p , q) → step G _ fourth n ∙ p , step Stable νd twice n ∙ q })
        (λ { (p , q) → step G _ fourth n ∙ p , step Stable νd twice n ∙ q }) (parity n)

  opaque
    six : (x : fst G) → Period 6 Stable (fst by-ν x)
    six x = T.rec (V.is-set _ _) (λ { (u , t) → multiply Stable (fst by-ν x) 3 2
      ∙ cong (pos 3 ℤ[ Stable ]·_) (sym t) ∙ three u }) (top x)

    action : (x : fst G) →
      (Period 252 G x × Period 3 Stable (fst by-ν x)) ⊎
      ((pos 252 ℤ[ G ]· x ≡ μη²) × (pos 3 ℤ[ Stable ]· fst by-ν x ≡ νd))
    action x = Sum.map (λ { (p , q) → first ∙ p , second ∙ q })
      (λ { (p , q) → first ∙ p , second ∙ q }) (parity n)
      where
      n : ℕ
      n = fst (represent x)
      t : pos n ℤ[ G ]· D.d ≡ pos 63 ℤ[ G ]· x
      t = snd (represent x)
      first : pos 252 ℤ[ G ]· x ≡ pos n ℤ[ G ]· (pos 4 ℤ[ G ]· D.d)
      first = multiply G x 4 63 ∙ cong (pos 4 ℤ[ G ]·_) (sym t) ∙ commute G 4 n D.d
      z : fst Stable
      z = fst by-ν x
      second : pos 3 ℤ[ Stable ]· z ≡ pos n ℤ[ Stable ]· νd
      second = sym (distrℤ· Stable z (pos 3) (pos 60)
        ∙ cong (pos 3 ℤ[ Stable ]· z V.·_) (multiply Stable z 10 6
          ∙ cong (pos 10 ℤ[ Stable ]·_) (six x) ∙ rUnitℤ· Stable (pos 10)) ∙ V.·IdR _)
        ∙ sym (homPresℤ· by-ν x (pos 63)) ∙ cong (fst by-ν) (sym t)
        ∙ homPresℤ· by-ν D.d (pos n)

  private
    H = Stem.G 11 6
    e : GroupEquiv G H
    e = Stem.stabilize 11 6
    up : GroupHom G H
    up = fst (fst e) , snd e

  mark : fst H
  mark = fst up μη²

  opaque
    live : mark ≡ 1π' 30 → ⊥
    live p = Order.nonzero (sym (retEq (fst e) μη²) ∙ cong (invEq (fst e))
      (p ∙ sym (IsGroupHom.pres1 (snd up))) ∙ retEq (fst e) (1π' 24))

    alternatives : (x : Bracket.Classes) → Bracket.Member x →
      Period 252 H x ⊎ ((pos 252 ℤ[ H ]· x ≡ mark) × (νd ≡ 1π' 30))
    alternatives x m = Sum.map
      (λ { (p , _) → compare ∙ cong (fst up) p ∙ IsGroupHom.pres1 (snd up) })
      (λ { (p , q) → compare ∙ cong (fst up) p , sym q ∙ cong (pos 3 ℤ[ Stable ]·_)
        (cong (fst post) s ∙ annihilated x m) ∙ rUnitℤ· Stable (pos 3) }) (action y)
      where
      y : fst G
      y = invEq (fst e) x
      s : fst up y ≡ x
      s = secEq (fst e) x
      compare : pos 252 ℤ[ H ]· x ≡ fst up (pos 252 ℤ[ G ]· y)
      compare = cong (pos 252 ℤ[ H ]·_) (sym s) ∙ sym (homPresℤ· up y (pos 252))

open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; distrℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.TwoValues using (module Cyclic)
open import SpectrumCharts using (G; class; from-base; third; third-at-one)
open SpectrumCharts.Products using (image)
open import SpectrumPairings using (read; read-class)
open import SectionMarkings using (module At)
open import ThreeByThree using (Period)
open import FourteenSpectrumSigns using (module NuLeft; module NuRight; nu-sign)
open import FourteenQuaternionicImage using (by-ν)
open import FourteenQuaternionicAxis using (νd)
open import FourteenthDescent using (Stable)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (ν)
import BetaOne as B
import FourteenCubicLetters as C
import FourteenCubicPeriods as P
import FourteenthBottom

import ElevenCanonicalTwo as D
import CubicMarked as Z
import BilinearCalculation
import ElevenComplete

module Out = At 14 0
module Eleven = Z.Integral
module A = GroupStr (snd (G 14 0))

hopf = class 3 11 (ν 0)
α = class 3 11 (B.α₁ 0)
d = image 11 3 D.d
z = image 11 3 Eleven.generator
binary = image 14 0 νd
ternary = image 14 0 C.product
value = NuLeft.product hopf z

private
  module Marks = Chart 503 (Stem.G 11 0) (Eleven.stable 0) using (detect; generator)
  module U = GroupStr (snd Stable)
  V = fst by-ν Eleven.generator

  abstract
    alpha : (k : ℕ) → ∣ Stem.suspend 3 (B.α₁ 0) k ∣₂ ≡ ∣ B.α₁ k ∣₂
    alpha zero = refl
    alpha (suc k) = cong (fst (fst (Stem.step 3 k))) (alpha k) ∙ B.step k

    evaluate : (a : fst (G 3 11)) (u : S₊∙ 19 →∙ S₊∙ 16)
      → fst (fst (read 3 11 11)) a ≡ ∣ u ∣₂ → (x : fst (Stem.G 11 0))
      → NuLeft.product a (image 11 3 x) ≡
        image 14 0 (fst (π'∘∙Hom 29 u) (fst (fst (Stem.stabilize 11 6)) x))
    evaluate a u t x = NuLeft.agrees a (image 11 3 x)
      ∙ cong (image 14 0) (cong₂ (λ g y → fst (post g) y) t
        (cong (fst (fst (Stem.stabilize 11 5))) (retEq (fst (from-base 11 3)) x)))
      where
        post : fst (Stem.G 3 11) → GroupHom (Stem.G 11 5) Stable
        post = ST.rec isSetGroupHom
          (λ (f : S₊∙ 19 →∙ S₊∙ 16) → compGroupHom
            (suspMapπ'Hom {A = S₊∙ 18} 28) (π'∘∙Hom 29 f))

abstract
  nu-action : (x : fst (Stem.G 11 0)) → NuLeft.product hopf (image 11 3 x) ≡
    image 14 0 (fst by-ν x)
  nu-action = evaluate hopf (ν 11) (read-class 3 11 11 (ν 0))

  nu-d : NuLeft.product hopf d ≡ binary
  nu-d = nu-action D.d

  alpha-z : NuLeft.product α z ≡ ternary
  alpha-z = evaluate α C.α (read-class 3 11 11 (B.α₁ 0) ∙ alpha 11) Eleven.generator
    ∙ cong (image 14 0) (cong (fst (π'∘∙Hom 29 C.α)) (sym (Eleven.at-one 6)))

  two : Period 2 (G 14 0) binary
  two = Out.period {2} νd FourteenthBottom.twice

  three : Period 3 (G 14 0) ternary
  three = Out.period {3} C.product P.first

  six : Period 6 (G 14 0) value
  six = subst (Period 6 (G 14 0)) (sym (nu-action Eleven.generator))
    (Out.period {6} V (FourteenGenerator.six Eleven.generator))

module Third = Cyclic 22 (third 11) hopf (third-at-one 11)
module Eleventh = Cyclic 502 (Eleven.spectrum 3) z
  (ElevenComplete.Spectrum.at-one 3 D.candidate Z.root)
private
  module Bilinear = BilinearCalculation.For NuLeft.by-right NuLeft.by-left NuLeft.agrees
    using (expand; left)
  abstract
    odd : pos 3 ℤ[ Stable ]· V ≡ νd
    odd = cong (pos 3 ℤ[ Stable ]·_) (cong (fst by-ν) (sym (Eleven.at-one 0)))
      ∙ Sum.rec (λ p → Empty.rec (snotz (Marks.detect 252 (fst p)))) snd (FourteenGenerator.action Marks.generator)

    alpha-coordinate : α ≡ pos 16 ℤ[ G 3 11 ]· hopf
    alpha-coordinate = cong (image 3 11) (B.α₁-class 0)
      ∙ homPresℤ· (At.to-section 3 11) ∣ ν 0 ∣₂ (pos 16)

    parts : (H : Group₀) (x : fst H) → Period 6 H x → (b t : fst H) →
      pos 3 ℤ[ H ]· x ≡ b → pos 16 ℤ[ H ]· x ≡ t → x ≡ GroupStr._·_ (snd H) b t
    parts H x h b t p q = sym (distrℤ· H x (pos 1) (pos 18) ∙
      cong₂ X._·_ (X.·IdR x) (multiply H x 3 6 ∙ cong (pos 3 ℤ[ H ]·_) h
        ∙ rUnitℤ· H (pos 3)) ∙ X.·IdR x)
      ∙ distrℤ· H x (pos 3) (pos 16) ∙ cong₂ X._·_ p q
      where module X = GroupStr (snd H)

abstract
  binary-component : pos 3 ℤ[ G 14 0 ]· value ≡ binary
  binary-component = cong (pos 3 ℤ[ G 14 0 ]·_) (nu-action Eleven.generator)
    ∙ sym (homPresℤ· Out.to-section V (pos 3)) ∙ cong Out.up odd

  ternary-component : pos 16 ℤ[ G 14 0 ]· value ≡ ternary
  ternary-component = sym (Bilinear.left {hopf} 16 alpha-coordinate z) ∙ alpha-z

  -- 3 + 16 = 1 mod 6. These are the two complementary projections.
  decompose : value ≡ binary A.· ternary
  decompose = parts (G 14 0) value six binary ternary binary-component ternary-component

  calculate : (x : fst (G 3 11)) (y : fst (G 11 3)) →
    NuLeft.product x y ≡ pos (Third.coefficient x) ℤ[ G 14 0 ]·
      (pos (Eleventh.coefficient y) ℤ[ G 14 0 ]· (binary A.· ternary))
  calculate x y = Bilinear.expand {hopf} {x} {z} {y} (Third.coefficient x) (Eleventh.coefficient y)
    (Third.expand x) (Eleventh.expand y) decompose

  reverse : (x : fst (G 3 11)) (y : fst (G 11 3)) →
    NuRight.product y x ≡ A.inv (pos (Third.coefficient x) ℤ[ G 14 0 ]·
      (pos (Eleventh.coefficient y) ℤ[ G 14 0 ]· (binary A.· ternary)))
  reverse x y = nu-sign x y ∙ cong A.inv (calculate x y)
