{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddTenth where

-- Five suspensions are an equivalence on all odd torsion in
-- π₁₇(S⁷). This does not require either Whitehead test.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π'; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; module At; sixteen; two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Signs as Signs using ()
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; module Eleven; from-nine; stable-nine)
import OctonionicSquare
open OctonionicSquare.Tenth using (module X; double)
import TenthKernels as K
import NineSquareEta as N
import NullHopf

stable = compGroupHom double from-nine

private
  open IsGroupHom
  module D = GroupStr (snd (A 7))
  module V = GroupStr (snd (A 9))
  module C = N.Cosets
  twice = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 2

  abstract
    read : (G : Group₀) (u x : fst G) (i : Fin 2) → pos (fst i) ℤ[ G ]· u ≡ x →
      (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u)
    read G u x = ℤ/2-elim {A = λ i → pos (fst i) ℤ[ G ]· u ≡ x →
      (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u)}
      (λ p → inl (sym p)) (λ p → inr (sym p ∙ GroupStr.·IdR (snd G) u))

    binary : pos 2 ℤ[ A 7 ]· N.obstruction ≡ D.1g
    binary = sym (multiply (A 7) X.bottom 2 12)
      ∙ snd (X.necessary 24 (cong (pos 24 ℤ[ A 8 ]·_) (sym K.mark-eight) ∙ K.K₈.period))

  module Seven = NullHopf.Binary double N.obstruction binary (λ x → transport (N.kernel x))
  module Nine = NullHopf.Binary E₉ K.K₉.u K.K₉.period (λ x p →
    T.map (λ { (i , q) → read (A 9) K.K₉.u x i q }) (transport (K.K₉.kernel x) p))
  module Ten = NullHopf.Binary E₁₀ K.K₁₀.u K.K₁₀.period (λ x p →
    T.map (λ { (i , q) → read (A 10) K.K₁₀.u x i q }) (transport (K.K₁₀.kernel x) p))
  module Last = NullHopf.Binary E₁₁ Eleven.square
    (Signs.At.double (A 11) Eleven.square ∙ Eleven.twice) (λ x p → T.∣ Eleven.kernel x p ∣₁)

  abstract
    side : (i : Fin 2) → isInIm double (fst twice (C.side i))
    side = ℤ/2-elim {A = λ i → isInIm double (fst twice (C.side i))}
      T.∣ D.1g , pres1 (snd double) ∙ sym (pres1 (snd twice)) ∣₁
      T.∣ X.bottom , sym N.carry ∣₁

    cover : (y : fst (A 9)) → isInIm double (fst twice y)
    cover y = T.rec T.squash₁ (λ { ((i , x , p) , e) →
      T.map2 (λ { (a , u) (b , v) → (a D.· pos 2 ℤ[ A 7 ]· b) ,
        pres· (snd double) a _ ∙ cong₂ V._·_ u
          (homPresℤ· double b (pos 2) ∙ cong (fst twice) v)
        ∙ sym (pres· (snd twice) (C.side i) x) ∙ cong (fst twice) e })
        (side i) p }) (N.covers y)

abstract
  kernel : (x : fst (A 7)) → isInKer stable x → pos 16 ℤ[ A 7 ]· x ≡ 1π' 17
  kernel x p = multiply (A 7) x 2 8 ∙ Seven.twice _ (homPresℤ· double x (pos 8)
    ∙ multiply (A 9) (fst double x) 2 4 ∙ Nine.twice _ (homPresℤ· E₉ (fst double x) (pos 4)
      ∙ multiply (A 10) (fst E₉ (fst double x)) 2 2
      ∙ Ten.twice _ (homPresℤ· E₁₀ (fst E₉ (fst double x)) (pos 2) ∙ Last.twice _ p)))

  cokernel : (y : fst (A 12)) → isInIm stable (pos 2 ℤ[ A 12 ]· y)
  cokernel y = T.rec T.squash₁ (λ { (v , e) → T.map
    (λ { (x , p) → x , cong (fst from-nine) p ∙ homPresℤ· from-nine v (pos 2)
      ∙ cong (pos 2 ℤ[ A 12 ]·_) e }) (cover v) }) (stable-nine y)

module Odd (r : ℕ) where
  module Map = At (π'-comm 15 {A = S₊∙ 7}) (π'-comm 20 {A = S₊∙ 12}) stable (suc (2 · r))
  module Killed = Map.Kernel 16 (sixteen r) kernel
  open Killed public using (reflect)
  open Killed.Cover 2 (two r) cokernel public using (equivalence)
