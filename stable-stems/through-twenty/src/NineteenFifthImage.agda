{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenFifthImage where

-- The previous E₅-kernel has order at most two. Of the 32 elements
-- of π₂₅(S¹¹), at least 16 therefore lift through H₆. This avoids
-- needing a sign comparison between two boundary conventions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound; isPropImageBound)
open import StemThree.BoundTransfers using (fin-bound)
open import FiniteKernelLift using (Family; chart)
open import KernelLabels using (Reach; restricted)
open import BinaryBounds using (Upper; Image; module Along)
open import NineteenSixExact using (A₅; A₆; c₅; c₆; Y; E₅; H; module On; finite; sixteen)
open import FourteenSevenEleven using (marked-eleven)
open import TenBinaryChart using (σ²₁₁; module Q)
open import FourteenSelected using (twenty-five-eleven)
open import SixHopfParity using (module L)
import EighteenFifthExact
import EighteenFifthBound
import EighteenSixExact as Old
import SixJames
import BinaryReach
import KernelFromLabels
open IsGroupHom

private
  u : Family 32 (fst Y)
  u = chart 16 2 (fst twenty-five-eleven)
  discrete : Discrete (fst Y)
  discrete = EquivPresDiscrete (fst twenty-five-eleven) (discreteΣ discreteFin (λ _ → discreteFin))

module At (h : SixJames.James) (p : SixJames.Agreement h) (m : Q.Mark Y σ²₁₁) where
  private
    module J = EighteenFifthExact.On h p using (module D; module F; boundary; hit; upper)
    module X = L.With h J.D.j (λ _ → refl) 22 using (include; project; square)
    module B = EighteenFifthBound.At.With h p m using (module V; kernel)
    d = J.boundary
    abstract
      killed : (x : fst Y) → isInKer Old.E₅ (fst d x)
      killed x = X.square (fst d x)
        ∙ cong (fst (L.Source.up 22)) (cong (fst X.project) (secEq (fst X.include , J.upper) (fst (J.F.B→fib 22) (fst (L.Target.down 23) x)))
          ∙ J.F.Im-B→fib⊂Ker-fib→A 22 (fst (J.F.B→fib 22) (fst (L.Target.down 23) x)) T.∣ fst (L.Target.down 23) x , refl ∣₁)
        ∙ pres1 (snd (L.Source.up 22))

      small : ImageBound 2 (fst d)
      small = image-via (fst d) (fst B.V.rest)
        (λ x → B.kernel (fst d x) (killed x)) (source-bound (fst B.V.rest) (fin-bound 2))

  abstract
    family : T.∥ Σ[ v ∈ Family 16 (fst Y) ] ((i : Fin 16) → Reach (H h) (fst v i)) ∥₁
    family = T.map (λ s → let v , t = KernelFromLabels.At.family d 1 15 u s discrete in v ,
      λ i → BinaryReach.lift c₆ (H h) 4 (fst v i) (sixteen _) (J.hit _ (t i)) finite)
      (small 32 (fst u))

abstract
  image : Upper {A₆} 256 c₆ → Image 16 c₅ E₅
  image bound r = T.rec2 (isPropImageBound 16 (fst (restricted c₅ E₅ r)))
    (λ { (h , p) m → T.rec (isPropImageBound 16 (fst (restricted c₅ E₅ r)))
      (λ { (v , t) → Along.factor c₅ c₆ E₅ (H h) (On.annihilate h p) 15 16 bound v t r })
      (At.family h p m) }) SixJames.extension marked-eleven
