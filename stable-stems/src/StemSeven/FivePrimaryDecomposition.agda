{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FivePrimaryDecomposition where

private
  module JamesSpanEight where
    -- Combining conjugation on CP³ with the James comparison removes
    -- the factor seven that comes from the tensor-square construction.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ)
    import Cubical.HITs.PropositionalTruncation as T
    open import StemSeven.FromThree using (S)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.JamesSpan using (scaled)
    open import StemSeven.JamesSpanStep using (CofibStep; factor)
    open import StemSeven.ProjectiveExtension using (obs)
    open import StemSeven.ProjectiveConjugateDegree using (degree)
    open import StemSeven.ProjectiveEight using (Result8; construct)
    open import StemSeven.SpanEight using (Span8)

    abstract
      build : EtaOnto → T.∥ Result8 ∥₁
      build eta = construct eta degree

      finish : EtaOnto → ((n : ℕ) → CofibStep n) → (v : Result8) → Span8 S (obs 4 (fst v))
      finish eta step (f , p) = scaled eta (factor step 1) (factor step 2) (factor step 3) 8 24 f p

private
  module EightExponent where
    -- Start with the smaller line coefficient provided by conjugation.
    -- Squaring on CP⁴ still gives the same period on the last obstruction.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
    open import Cubical.Data.Int using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.ProjectiveExtension using (module CP; L; obs; power)
    open import StemSeven.ProjectiveThree using (power-times)
    open import StemSeven.ProjectiveFour using (bottom)
    open import StemSeven.ProjectiveDouble using (square)
    open import StemSeven.ProjectiveBasis using (twice)
    open import StemSeven.ProjectiveAddition using (scale)
    open import StemSeven.ProjectiveLast using (G)
    open import StemSeven.ProjectiveFifth using (agree)
    open import StemSeven.ProjectiveDegree using (degree-four)
    open import StemSeven.ProjectiveEight using (Result8; construct)
    open import StemSeven.ProjectiveConjugateDegree using (degree)
    open import StemSeven.SpanEight using (Span8)
    import StemSeven.SpanEight as Span

    private
      module H = GroupStr (snd G)
      commute : (n : ℕ) (x : L) → power n (power 2 x) ≡ power 2 (power n x)
      commute n x = power-times n 2 x ∙ cong (λ k → power k x) (·-comm n 2) ∙ sym (power-times 2 n x)

      compare : (v : Result8) → (z : CP.HP 1) →
        fst v (square 4 (bottom z)) ≡ power 2 (fst v (bottom z))
      compare (g , e) z = e (square 1 z)
        ∙ cong (power 8 ∘ power 24) (twice z)
        ∙ cong (power 8) (commute 24 _) ∙ commute 8 _
        ∙ cong (power 2) (sym (e z))

      annihilate : (x : fst G) →
        pos 8 ℤ[ G ]· (pos 32 ℤ[ G ]· x) ≡ pos 8 ℤ[ G ]· (pos 2 ℤ[ G ]· x) →
        pos 240 ℤ[ G ]· x ≡ H.1g
      annihilate x p = GroupTheory.·CancelR G (pos 16 ℤ[ G ]· x)
        (sym (distrℤ· G x (pos 240) (pos 16)) ∙ multiply G x 8 32
          ∙ p ∙ sym (multiply G x 8 2) ∙ sym (H.·IdL _))

    abstract
      period : EtaOnto → (v : Result8) → pos 240 ℤ[ G ]· obs 4 (fst v) ≡ 1π' 10
      period eta v = annihilate (obs 4 (fst v))
        (cong (pos 8 ℤ[ G ]·_) (sym (degree-four (fst v)))
          ∙ agree eta (fst v ∘ square 4) (power 2 ∘ fst v) (compare v)
          ∙ cong (pos 8 ℤ[ G ]·_) (scale 4 2 (fst v)))

    module On (eta : EtaOnto) (span : (v : Result8) → Span8 G (obs 4 (fst v))) where
      private
        module At (v : Result8) = Span.On G (π'-comm 8) (obs 4 (fst v)) (span v) (period eta v)
      abstract
        exponent : (x : fst G) → pos 46080 ℤ[ G ]· x ≡ H.1g
        exponent x = T.rec (H.is-set _ _) (λ v → At.exponent v x) (construct eta degree)

        odd : (r : ℕ) (x : fst G) → pos (suc (2 · r)) ℤ[ G ]· x ≡ H.1g → pos 45 ℤ[ G ]· x ≡ H.1g
        odd r x p = T.rec (H.is-set _ _) (λ v → At.odd v r x p) (construct eta degree)

private
  module FiveChart where
    -- The marked chart is a proposition. In particular the existence
    -- of an extension over CP⁴ need only be propositional.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (equivEq)
    open import Cubical.Data.Sigma using (Σ≡Prop)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡; kerGroup)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

    private
      F = ℤGroup/ 5
      one : Fin 5
      one = 1 , tt
      coordinate : (i : Fin 5) → pos (fst i) ℤ[ F ]· one ≡ i
      coordinate (0 , _) = toℕ-injective {k = 5} refl
      coordinate (1 , _) = toℕ-injective {k = 5} refl
      coordinate (2 , _) = toℕ-injective {k = 5} refl
      coordinate (3 , _) = toℕ-injective {k = 5} refl
      coordinate (4 , _) = toℕ-injective {k = 5} refl
      coordinate (suc (suc (suc (suc (suc _)))) , ())

    module _ {B : Group₀} (f : GroupHom B B) (z : fst B) where
      Marked : Type₀
      Marked = Σ[ e ∈ GroupEquiv F (kerGroup f) ] fst (fst (fst e) one) ≡ z

      private
        at : (p : Marked) (i : Fin 5) →
          fst (fst (fst (fst p)) i) ≡ pos (fst i) ℤ[ B ]· z
        at (e , hit) i = cong (fst ∘ fst (fst e)) (sym (coordinate i))
          ∙ homPresℤ· g one (pos (fst i)) ∙ cong (pos (fst i) ℤ[ B ]·_) hit
          where
          open import Cubical.Foundations.Function using (_∘_)
          g : GroupHom F B
          g = compGroupHom (GroupEquiv→GroupHom e)
            (fst , makeIsGroupHom (λ _ _ → refl))

      abstract
        unique : isProp Marked
        unique p q = Σ≡Prop (λ _ → GroupStr.is-set (snd B) _ _)
          (GroupEquiv≡ (equivEq (funExt λ i → kerGroup≡ f (at p i ∙ sym (at q i)))))

private
  module FivePrimary where
    -- Uniform cyclic charts for all the positive powers of five.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat using (ℕ; suc; _^_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm; π')
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.JamesFibre using (Map; Chart)
    open import StemSeven.JamesThirdStem using (EtaOnto)
    open import StemSeven.Projection using (G; Projection; SphereFibre)
    open import StemSeven.FromThree using (S)
    open import StemSeven.Stable using (K; bridge)
    open import StemSeven.SixKernel using (E)
    open import StemSeven.SixOdd using (module Low; module High)
    open import StemSeven.StableTorsion using (module Stable)
    open import StemSeven.JamesSpanStep using (finish)
    open import StemSeven.JamesStageCone using (step)
    open import StemSeven.ProjectiveFour using (Result)
    open import StemSeven.ProjectiveExtension using (obs)
    open import StemSeven.FifthWitness using (detects)
    open FiveChart using (Marked; unique)
    open import StemSeven.SpanSpectrum using (send)
    import StemSeven.SpanSpectrum as Spectrum
    import StemSeven.FifthWitness as Witness
    import StemSeven.SpanFive as Span

    power : ℕ → ℕ
    power n = 5 ^ suc n

    module On (eta : EtaOnto) where
      private
        module F = Witness.On eta
        module From (v : Result) where
          y = obs 4 (fst v)
          relation = finish eta step v
          module A = Span.On S (π'-comm 8 {A = S₊∙ 3}) y relation (F.kills v) (detects v)
          low : (n : ℕ) → Marked (Low.scale (power n)) F.element
          low n = A.primary n , A.primary-one n ∙ sym (F.agrees v)

      abstract
        low : (n : ℕ) → Marked (Low.scale (power n)) F.element
        low n = T.rec (unique _ _) (λ v → From.low v n) F.build

      module Up (q : Map) (chart : Chart q) (e : isContr (π' 11 (S₊∙ 7)))
        (h : Projection) (s : SphereFibre h) where
        private
          module Choice (v : Result) where
            open From v using (y; relation)
            module A = Spectrum.On.From q chart e h s y relation (F.kills v) (detects v)

            high : (n : ℕ) → Marked (High.scale (power n)) (fst E F.element)
            high n = A.high n , A.high-one n ∙ sym (homPresℤ· E y (pos 48))
              ∙ cong (fst E) (sym (F.agrees v))

            stable : (n : ℕ) → Marked (Stable.scale (power n)) (fst send F.element)
            stable n = A.stable n , A.stable-one n ∙ sym (homPresℤ· send y (pos 48))
              ∙ cong (fst send) (sym (F.agrees v))

        abstract
          high : (n : ℕ) → Marked (High.scale (power n)) (fst E F.element)
          high n = T.rec (unique _ _) (λ v → Choice.high v n) F.build

          stable : (n : ℕ) → Marked (Stable.scale (power n)) (fst send F.element)
          stable n = T.rec (unique _ _) (λ v → Choice.stable v n) F.build

private
  module StablePrimes where
    -- Split the stable group itself. The subgroups below are those
    -- defined by the standard bridge from π₁₆(S⁹) to the spectrum.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Equiv using (secEq)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
    open import Cubical.Algebra.Group.Base using (Group₀)
    open import Cubical.Algebra.Group.DirProd using (DirProd)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.StableSplit using (Period; extension; along)
    open import StemSeven.Stable using (K; bridge)
    open import StemSeven.Projection using (G)
    import StemSeven.TorsionBridge as B
    import StemSeven.StableSplit as Split
    import StemSeven.TorsionTransfer as TT

    private
      S = π'Gr 9 (S₊∙ 3)

    module Transfer (G' K' : Group₀) (abelian : TT.Comm G') (bridge' : GroupEquiv G' K') where
      open B.Along G' K' abelian bridge' using (module Stable)

      private
        open IsGroupHom
        f = GroupEquiv→GroupHom bridge'
        g = GroupEquiv→GroupHom (invGroupEquiv bridge')

        comm : TT.Comm K'
        comm x y = sym (secEq (fst bridge') _) ∙ cong (fst f)
          (pres· (snd g) x y ∙ abelian (fst g x) (fst g y)
          ∙ sym (pres· (snd g) y x)) ∙ secEq (fst bridge') _

      module On (E : GroupHom S G') (lower-period : Period S 46080)
        (times-48 : (x : fst G') → isInIm E (pos 48 ℤ[ G' ]· x)) where

        abstract
          high-period : Period G' 2211840
          high-period = extension E 46080 48 lower-period times-48

          stable-period : Period K' 2211840
          stable-period = along bridge' 2211840 high-period

        private
          module H = Split.On G' abelian high-period
          module A = Split.On K' comm stable-period

        open A public using (project; formula; lands; fixes; idempotent; complement; odd)

        split : GroupEquiv (DirProd (Stable.group 5) (DirProd (Stable.group 27) (Stable.group 16384))) K'
        split = A.split

        calculate : GroupEquiv (ℤGroup/ 5) (Stable.group 5) →
          GroupEquiv (DirProd (ℤGroup/ 5) (DirProd (Stable.group 27) (Stable.group 16384))) K'
        calculate = A.calculate

    open Transfer G K (π'-comm 14 {A = S₊∙ 9}) bridge public using (module On)

-- Determine the entire five-primary part, with a marked generator.
-- Separate it from the remaining two primary components.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.OddTorsionBounds public
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.JamesStageCone public using (step)
open import StemSeven.JamesSpanStep public using (factor; finish)
  renaming (chart to cells)
open import StemSeven.SpanSpectrum using (send)

module LowerExponent = EightExponent.On eta-onto (JamesSpanEight.finish eta-onto step)
module LowerFive = FivePrimary.On eta-onto

five-low : (n : ℕ) → GroupEquiv (ℤGroup/ 5) (Low.group (5 ^ suc n))
five-low n = fst (LowerFive.low n)

five-low-one : (n : ℕ) → fst (fst (fst (five-low n)) (1 , tt)) ≡ Five.element
five-low-one n = snd (LowerFive.low n)

module Primary (h : Projection) (s : SphereFibre h) where
  open Progress h s public
  module Primes = StablePrimes.On E LowerExponent.exponent times-48
  private
    module Up = LowerFive.Up q chart fourth-stem h s

  five-high : (n : ℕ) → GroupEquiv (ℤGroup/ 5) (High.group (5 ^ suc n))
  five-high n = fst (Up.high n)

  five-stable : (n : ℕ) → GroupEquiv (ℤGroup/ 5) (Stable.group (5 ^ suc n))
  five-stable n = fst (Up.stable n)

  five-high-one : (n : ℕ) → fst (fst (fst (five-high n)) (1 , tt)) ≡ fst E Five.element
  five-high-one n = snd (Up.high n)

  five-stable-one : (n : ℕ) → fst (fst (fst (five-stable n)) (1 , tt)) ≡ fst send Five.element
  five-stable-one n = snd (Up.stable n)

  decomposition : GroupEquiv
    (DirProd (ℤGroup/ 5) (DirProd (Stable.group 27) (Stable.group 16384))) K
  decomposition = Primes.calculate (five-stable 0)
