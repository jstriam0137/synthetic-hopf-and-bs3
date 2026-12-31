{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KleinByKlein where

-- An extension of two Klein groups in which the operation
-- of doubling a lift has rank one. The second lift is an
-- involution, and the other kernel summand completes the basis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso; compIso; idIso)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso; ≡-×)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound
open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SplitKernel using (C₂; Klein; e₁; e₂)
open import CyclicStabilization using (combine)
open import PlaneExtension using (exhaust; marked; C₄)
open import PrimeTransfer using (Reduced; module Powers)
open IsGroupHom

Model = DirProd C₄ Klein
private
  module K = GroupStr (snd Klein)
  module B = GroupStr (snd C₂)
  module C = GroupStr (snd C₄)
  small : Bound 4 (fst Klein)
  small = isomorphism-bound (invIso (Iso-Fin×Fin-Fin· {2} {2})) (fin-bound 4)
  keys = isoToEquiv (invIso (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2}))
    (Iso-Fin×Fin-Fin· {4} {4})))

abstract
  two : (x : fst Klein) → Period 2 Klein x
  two (i , j) = ≡-× (bit i) (bit j)
    where
    bit : (i : fst C₂) → Period 2 C₂ i
    bit = ℤ/2-elim {A = Period 2 C₂} refl refl

module Embedding {G : Group₀} (c : Comm G) (h : GroupHom G Klein) (u : GroupHom Klein G)
  (mono : isInjective u) (killed : (x : fst Klein) → isInKer h (fst u x)) where
  private module A = GroupStr (snd G)

  module With (x y : fst G) (first : fst h x ≡ e₁) (second : fst h y ≡ e₂)
    (double : pos 2 ℤ[ G ]· x ≡ fst u e₁) (period : Period 2 G y) where
    private
      abstract
        four : Period 4 G x
        four = multiply G x 2 2 ∙ cong (pos 2 ℤ[ G ]·_) double ∙ send {n = 2} u e₁ (two e₁)

      module X = Generated G x 3 four
      module Y = Generated G y 1 period
      module Z = Generated G (fst u e₂) 1 (send {n = 2} u e₂ (two e₂))
      g = combine c Y.hom Z.hom
    map = combine c X.hom g

    private
      abstract
        read-z : (k : fst C₂) → Z.map k ≡ fst u (fzero , k)
        read-z = ℤ/2-elim {A = λ k → Z.map k ≡ fst u (fzero , k)}
          (sym (pres1 (snd u))) (A.·IdR _)

        read-y : (j : fst C₂) → fst h (Y.map j) ≡ (fzero , j)
        read-y = ℤ/2-elim {A = λ j → fst h (Y.map j) ≡ (fzero , j)}
          (pres1 (snd h)) (cong (fst h) (A.·IdR _) ∙ second)

        read : (i : fst C₄) (j k : fst C₂) → fst h (fst map (i , j , k)) ≡
          ((pos (fst i) ℤ[ Klein ]· e₁) K.· (fzero , j))
        read i j k = pres· (snd h) (X.map i) (fst g (j , k)) ∙ cong₂ K._·_
          (homPresℤ· h x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Klein ]·_) first)
          (pres· (snd h) (Y.map j) (Z.map k) ∙ cong₂ K._·_ (read-y j)
            (cong (fst h) (read-z k) ∙ killed (fzero , k)) ∙ K.·IdR _)

        inject : isInjective map
        inject (i , j , k) t = decide i (sym (read i j k) ∙ cong (fst h) t ∙ pres1 (snd h)) t
          where
          clean : (r : fst C₄) → j ≡ fzero → isInKer map (r , j , k) →
            X.map r A.· fst u (fzero , k) ≡ A.1g
          clean r p q = sym (cong (X.map r A.·_) (cong₂ A._·_ (cong Y.map p)
            (read-z k) ∙ A.·IdL _)) ∙ q
          decide : (r : fst C₄) → ((pos (fst r) ℤ[ Klein ]· e₁) K.· (fzero , j)) ≡ K.1g →
            isInKer map (r , j , k) → (r , j , k) ≡ GroupStr.1g (snd Model)
          decide (0 , _) p q = ≡-× refl (≡-× a (cong snd (mono (fzero , k)
            (sym (A.·IdL _) ∙ clean C.1g a q))))
            where a : j ≡ fzero
                  a = sym (B.·IdL j) ∙ cong snd p
          decide (1 , _) p _ = Empty.rec (snotz (cong (λ u → fst (fst u)) p))
          decide (2 , _) p q = Empty.rec (snotz (cong (λ u → fst (fst u))
            (mono (e₁ K.· (fzero , k)) (pres· (snd u) e₁ (fzero , k) ∙ cong (A._· fst u (fzero , k))
              (sym double) ∙ clean (2 , tt) (sym (B.·IdL j) ∙ cong snd p) q))))
          decide (3 , _) p _ = Empty.rec (snotz (cong (λ u → fst (fst u)) p))
          decide (4 , ()) _ _

    monic : isInjective map
    monic = inject

    module Full (bound : Bound 16 (fst G)) where
      chart : GroupEquiv Model G
      chart = exhaust keys bound map inject

      abstract
        first-axis : fst (fst chart) (fone , K.1g) ≡ x
        first-axis = marked keys bound map inject _ ∙ cong (X.map fone A.·_) (A.·IdL _) ∙ A.·IdR _ ∙ A.·IdR _

        second-axis : fst (fst chart) (fzero , e₁) ≡ y
        second-axis = marked keys bound map inject _ ∙ A.·IdL _ ∙ A.·IdR _ ∙ A.·IdR _

        last-axis : fst (fst chart) (fzero , e₂) ≡ fst u e₂
        last-axis = marked keys bound map inject _ ∙ A.·IdL _ ∙ A.·IdL _ ∙ A.·IdR _

module At {G : Group₀} (c : Comm G) (h : GroupHom G Klein) (u : GroupHom Klein G)
  (mono : isInjective u) (killed : (x : fst Klein) → isInKer h (fst u x))
  (cover : (x : fst G) → isInKer h x → isInIm u x) where
  private module A = GroupStr (snd G)
  bound : Bound 16 (fst G)
  bound = extension idGroupHom h {m = 4} {n = 4} (λ n f → small n (λ i → fst h (f i)))
    (image-via (kernel-read idGroupHom h) (fst u) (λ { (v , t) → cover v t }) (source-bound (fst u) small))

  module With (x y : fst G) (first : fst h x ≡ e₁) (second : fst h y ≡ e₂)
    (double : pos 2 ℤ[ G ]· x ≡ fst u e₁) (period : Period 2 G y) where
    module Base = Embedding.With c h u mono killed x y first second double period
    open Base public using (map)
    open Base.Full bound public

module On {G Y : Group₀} (c : Comm G) (d : Comm Y) (h : GroupHom G Y)
  (u : GroupHom Klein G) (mono : isInjective u) (killed : (x : fst Klein) → isInKer h (fst u x))
  (cover : (z : fst G) → Period 8 G z → isInKer h z → isInIm u z)
  (small-y : Reduced 2 Y) (e : GroupEquiv Klein (Torsion.group Y d 2)) where
  private module A = Torsion G c 4
  module D = Torsion Y d 2
  private module U = GroupStr (snd G)
  private module V = GroupStr (snd Y)
  private module M = Powers 2 Y small-y
  private
    abstract
      enlarge : (x : fst G) → Period 2 G x → Period 4 G x
      enlarge x t = multiply G x 2 2 ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G _

      extend : (x : fst G) → Period 4 G x → Period 8 G x
      extend x t = multiply G x 2 4 ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G _

      two-u : (x : fst Klein) → Period 2 G (fst u x)
      two-u x = send {n = 2} u x (two x)

      small-image : (x : fst A.group) → Period 2 Y (fst h (fst x))
      small-image (x , t) = M.reduce 2 _ (send {n = 4} h x t)

  abstract
    reduced : Reduced 4 G
    reduced x q = multiply G x 2 2 ∙ T.rec (U.is-set _ _)
      (λ { (v , t) → cong (pos 2 ℤ[ G ]·_) (sym t) ∙ two-u v })
      (cover (pos 2 ℤ[ G ]· x) (sym (multiply G x 8 2) ∙ multiply G x 4 4 ∙ q)
        (homPresℤ· h x (pos 2) ∙ M.reduce 4 _ (send {n = 16} h x (multiply G x 4 4 ∙ q))))

  private
    inject : GroupHom Klein A.group
    inject = (λ i → fst u i , enlarge _ (two-u i)) ,
      makeIsGroupHom (λ i j → kerGroup≡ A.scale (pres· (snd u) i j))
    to : GroupHom A.group D.group
    to = (λ i → fst h (fst i) , small-image i) ,
      makeIsGroupHom (λ i j → kerGroup≡ D.scale (pres· (snd h) (fst i) (fst j)))
    v = compGroupHom to (GroupEquiv→GroupHom (invGroupEquiv e))
    read = GroupEquiv→GroupHom e
    ca : Comm A.group
    ca x y = kerGroup≡ A.scale (c (fst x) (fst y))

    abstract
      inner : (x : fst A.group) → isInKer v x → isInIm inject x
      inner x p = T.map (λ { (i , t) → i , kerGroup≡ A.scale t })
        (cover (fst x) (extend _ (snd x)) (cong fst
          (sym (secEq (fst e) (fst to x)) ∙ cong (fst read) p ∙ pres1 (snd read))))

      readout : (x : fst A.group) (i : fst Klein) → fst h (fst x) ≡ fst (fst read i) → fst v x ≡ i
      readout x i q = cong (invEq (fst e)) (kerGroup≡ D.scale q) ∙ retEq (fst e) i

      vanish : (x : fst Klein) → isInKer v (fst inject x)
      vanish x = readout (fst inject x) K.1g (killed x ∙ sym (cong fst (pres1 (snd read))))

    module Base = At ca v inject (λ x t → mono x (cong fst t)) vanish inner

  module With (x y : fst G)
    (first : fst h x ≡ fst (fst read e₁)) (second : fst h y ≡ fst (fst read e₂))
    (double : pos 2 ℤ[ G ]· x ≡ fst u e₁) (period : Period 2 G y) where
    private
      a b : fst A.group
      a = x , multiply G x 2 2 ∙ cong (pos 2 ℤ[ G ]·_) double ∙ two-u e₁
      b = y , enlarge y period
      module Result = Base.With a b (readout a e₁ first) (readout b e₂ second)
        (kerGroup≡ A.scale double) (kerGroup≡ A.scale period)

    chart : GroupEquiv Model A.group
    chart = Result.chart

    abstract
      first-axis : fst (fst (fst chart) (fone , K.1g)) ≡ x
      first-axis = cong fst Result.first-axis

      second-axis : fst (fst (fst chart) (fzero , e₁)) ≡ y
      second-axis = cong fst Result.second-axis

      last-axis : fst (fst (fst chart) (fzero , e₂)) ≡ fst u e₂
      last-axis = cong fst Result.last-axis

      half-axis : fst (fst (fst chart) ((2 , tt) , K.1g)) ≡ fst u e₁
      half-axis = cong fst (homPresℤ· (GroupEquiv→GroupHom chart) (fone , K.1g) (pos 2))
        ∙ cong (pos 2 ℤ[ G ]·_) first-axis ∙ double
