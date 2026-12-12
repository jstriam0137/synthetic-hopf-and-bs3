{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BoundsFromThreeSphere where

private
  module Lower240Stable where
    open import Cubical.Foundations.Prelude hiding (lower)
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Functions.Embedding using (_↪_; compEmbedding; Equiv→Embedding)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat.Base using (ℕ)
    open import Cubical.Data.Nat.Mod using (_mod_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.Synthesis using (Projection; SphereFibre; G; K; Odd; bridge; module SS)
    open import StemSeven.Reduction using (module GG)
    import StemSeven.Synthesis as S
    import StemSeven.Lower240 as Grid
    import StemSeven.PrimePieces as Pieces
    import StemSeven.Parity as P

    module On (h : Projection) (q : SphereFibre h)
      (detect : (n : ℕ) → pos n ℤ[ G ]· S.On.x h q ≡ GG.1g → n mod 16 ≡ 0)
      (o : Odd) where
      private
        module H = P.On h q using (mono)
        module Y = Pieces.Given o using (c; b; by-three; by-five; period)
        period : pos 15 ℤ[ G ]· Y.c ≡ GG.1g
        period = sym (homPresℤ· P.double Y.b (pos 15)) ∙ cong (fst P.double) Y.period
          ∙ IsGroupHom.pres1 (snd P.double)
        three : ¬ pos 5 ℤ[ G ]· Y.c ≡ GG.1g
        three p = Y.by-three (H.mono _ (homPresℤ· P.double Y.b (pos 5) ∙ p))
        five : ¬ pos 3 ℤ[ G ]· Y.c ≡ GG.1g
        five p = Y.by-five (H.mono _ (homPresℤ· P.double Y.b (pos 3) ∙ p))
        module T = Grid.On G (S.On.x h q) detect Y.c period three five using (embedding)

      abstract
        lower : Fin 240 ↪ fst K
        lower = compEmbedding (Equiv→Embedding (fst bridge)) T.embedding

private
  module JamesAdemTest where
    -- A single universal factorization test. It contains no information
    -- about the seventh stem, homotopy groups or the James construction.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.HLevels using (isOfHLevel)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Data.Empty using (isProp⊥)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.ZCohomology.Base using (coHomK)
    open import StemSeven.JamesAdemOperation public using (OnPairs)
    open import StemSeven.JamesAdemCube public using (Detects; Signed; cube)
    import StemSeven.JamesAdemCube as A
    open import StemSeven.JamesThirdCell using (Nonzero)

    Data : Type₁
    Data = Σ[ V ∈ Type₀ ] Σ[ Y ∈ Type₀ ]
      Σ[ φ ∈ (coHomK 4 → V) ] Σ[ ψ ∈ (V → Y) ] Σ[ ρ ∈ (coHomK 12 → Y) ]
        isConnected 7 V × isOfHLevel 10 V × isConnected 11 Y ×
        PT.∥ OnPairs φ ∥₁ × Detects ρ × Signed ρ × ((x : coHomK 4) → ρ (cube x) ≡ ψ (φ x))

    Test : Type₁
    Test = PT.∥ Data ∥₁

    abstract
      nonzero : Test → Nonzero
      nonzero test p = PT.rec isProp⊥ (λ { (V , Y , φ , ψ , ρ , c , l , k , pairs , det , sign , adem) →
        A.From.nonzero V Y c l k φ ψ ρ pairs det sign adem p }) test

-- The lower route has no quaternionic, η-surjectivity, fourth-stem,
-- or attaching-coefficient arguments. Size and odd survival are separate.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemSeven.TwoPrimaryCriterion public using (Projection; SphereFibre; G; K; D₇; Size;
  Odd; bridge; StableStem; Stem; Conditions; FibreCalculation; OddTests; AtOne; module SS)
open import StemSeven.FourthStem public using (suspension-zero; eta-onto; fourth-stem)
open import StemSeven.FourthStem using (q; chart; two-cosets)
open import StemSeven.JamesCoefficient public using (absolute)
open import StemSeven.JamesThirdCell public using (Nonzero)
open import StemSeven.TripleBottom public using (OddThree)
open import StemSeven.FromThree public using (Fifteen)
open import StemSeven.JamesModThreeWeak public using () renaming (Test to CubeTest; nonzero to cube-boundary)
import StemSeven.JamesModThreeWeak as Cube
import StemSeven.TripleBottom as Bottom
import StemSeven.TwoPrimaryCriterion as Five

import StemSeven.Lower as Lower
import StemSeven.PrimePieces as Pieces
import StemSeven.Parity as P
open import StemSeven.Reduction using (module GG)

Small = Bound 15 (π' 10 (S₊∙ 3))
private
  module L = Bottom.On q chart fourth-stem using (survives; upper; odd)

abstract
  odd-survives : OddThree → Odd
  odd-survives = L.survives

  image-bound : Small → Nonzero → Lower.Upper
  image-bound small nz = L.upper (two-cosets nz) small

module On (h : Projection) (s : SphereFibre h) where
  open Five.On h s public using (x; σ; divides-sixteen; one-twenty; first-sixteen;
    criterion; abstract-group; specified; divides-at-nine; module FromSize)
  module WithOdd (o : Odd) where
    open Lower240Stable.On h s divides-at-nine o public using (lower)

  abstract
    from-three-lower : OddThree → Fin 240 ↪ fst K
    from-three-lower t = WithOdd.lower (odd-survives t)

    from-three-size : Small → Nonzero → Size
    from-three-size b n = Lower.On.bound h s (image-bound b n)

    from-three : Fifteen → Nonzero → StableStem
    from-three i n = abstract-group (from-three-size (Bottom.small i) n) (L.odd i)

    from-cube : Fifteen → CubeTest → StableStem
    from-cube i t = from-three i (cube-boundary t)

  module FromThree (i : Fifteen) (n : Nonzero) where
    open FromSize (from-three-size (Bottom.small i) n) (L.odd i) public
      using (stable; equivalence; at-one; generator; fibre)
